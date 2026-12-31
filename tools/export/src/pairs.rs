//! The command `covers`: for each row "A, B" of a table of pairs (A replaces B): can A stand wherever B is used?
//! All pairs together are the table of allowed renamings: B's name counts as A's.
use crate::Res;
use crate::covers::{Dirs, Known, Verdict, compare, covers};
use crate::line::Kind;
use crate::pack::Pack;
use crate::term::Lib;
use std::collections::{HashMap, HashSet};
use std::fmt::Write as _;
use std::path::Path;
use std::sync::atomic::{AtomicUsize, Ordering};

const THREADS: usize = 2;

fn parallel<T: Sync, R: Send>(xs: &[T], f: impl Fn(&T) -> R + Sync) -> Vec<R> {
    let next = AtomicUsize::new(0);
    let mut all: Vec<(usize, R)> = std::thread::scope(|s| {
        let work: Vec<_> = (0..THREADS).map(|_| std::thread::Builder::new().stack_size(1 << 30).spawn_scoped(s, || {
            let mut out = vec![];
            loop { let i = next.fetch_add(1, Ordering::Relaxed); let Some(x) = xs.get(i) else { return out }; out.push((i, f(x))); }
        }).unwrap()).collect();
        work.into_iter().flat_map(|w| w.join().unwrap()).collect()
    });
    all.sort_by_key(|x| x.0);
    all.into_iter().map(|x| x.1).collect()
}

/// `_private.Module.0.Foo` is `Foo` in the text.
fn plain(n: &str) -> &str { if n.starts_with("_private.") { n.split_once(".0.").map_or(n, |x| x.1) } else { n } }

/// PAIRS: A, B, file of A, file of B. OUT: answer, A, B, reason, notes, then who uses B.
pub fn pairs(dir: &Path, cited: &Path, files: &Path, pairs: &Path, out: &Path) -> Res {
    let pack = Pack::open(dir)?;
    let (mut by_name, mut row, mut ctors): (HashMap<String, Vec<u32>>, HashMap<u32, u32>, HashMap<u32, Vec<u32>>) = Default::default();
    let names: Vec<String> = (0..pack.decls()).map(|i| pack.name(pack.decl(i).name)).collect();
    for i in 0..pack.decls() {
        let d = pack.decl(i);
        row.insert(d.name, i);
        by_name.entry(plain(&names[i as usize]).into()).or_default().push(i);
        if d.kind == Kind::Ctor { ctors.entry(d.group).or_default().push(i); }
    }
    let text = std::fs::read_to_string(pairs)?;
    let one = |n: &str, file: &str| -> Option<u32> {
        let v = by_name.get(n)?;
        let module = file.trim_end_matches(".lean").replace('/', ".");
        v.iter().copied().find(|&i| !module.is_empty() && names[i as usize].contains(&format!("{module}.0."))).or(v.iter().copied().find(|&i| !names[i as usize].starts_with("_private"))).or(if v.len() == 1 { Some(v[0]) } else { None })
    };
    let rows: Vec<Vec<&str>> = text.lines().map(|l| l.split('\t').collect()).collect();
    let found: Vec<Option<(u32, u32)>> = rows.iter().map(|r| Some((one(r[0], r.get(2).unwrap_or(&""))?, one(r[1], r.get(3).unwrap_or(&""))?))).collect();
    let direct: HashMap<u32, u32> = found.iter().flatten().map(|&(a, b)| (b, a)).filter(|(b, a)| a != b).collect();
    // What Lean made of a definition is renamed with it: `X.f` as `X'.f`.
    let mut rename = direct.clone();
    let heads: HashMap<&str, &str> = direct.iter().map(|(b, a)| (plain(&names[*b as usize]), plain(&names[*a as usize]))).collect();
    for i in 0..pack.decls() {
        let n = plain(&names[i as usize]);
        if rename.contains_key(&i) { continue; }
        let mut end = n.len();
        while let Some(k) = n[..end].rfind('.') {
            end = k;
            let Some(h) = heads.get(&n[..k]) else { continue };
            if let Some(&j) = by_name.get(&format!("{h}{}", &n[k..])).and_then(|v| v.first()) { if j != i { rename.insert(i, j); } }
            break;
        }
    }
    let end = |mut i: u32| { for _ in 0..9 { match rename.get(&i) { Some(&j) => i = j, None => break } } i };
    let rename: HashMap<u32, u32> = rename.keys().map(|&i| (i, end(i))).collect();
    let lib = Lib { pack: &pack, row, rename, ctors };
    let id = |n: &str| by_name.get(n).and_then(|v| v.iter().copied().find(|&i| names[i as usize] == n)).unwrap_or(u32::MAX - 1);
    let k = Known { and: id("And"), or: id("Or"), exists: id("Exists"), eventually: id("Filter.Eventually"), frequently: id("Filter.Frequently"), inv: id("Inv.inv"), pow: id("HPow.hPow"), cast: id("Nat.cast"), div: id("HDiv.hDiv"), real: id("Real"), le: id("LE.le"), lt: id("LT.lt"), ge: id("GE.ge"), gt: id("GT.gt"), ne: id("Ne"), eq: id("Eq"), not: id("Not"), prime: id("Nat.Prime"), fact: id("Fact"), odd: id("Odd"), of_nat: id("OfNat.ofNat") };

    // SAFETY: `facts` has finished both files.
    let map = |n: &str| -> Res<memmap2::Mmap> { Ok(unsafe { memmap2::Mmap::map(&std::fs::File::open(cited.join(n))?)? }) };
    let (cites, ends) = (map("cited")?, map("cited.ends")?);
    let (cites, ends): (&[u32], &[u64]) = (bytemuck::cast_slice(&cites), bytemuck::cast_slice(&ends));
    let part = |k: usize| &cites[if k == 0 { 0 } else { ends[k - 1] as usize }..ends[k] as usize];

    // Definitions first: which say something else, themselves or through others.
    let theorem = |i: u32| pack.decl(i).kind == Kind::Theorem;
    let mut defs: Vec<(u32, u32)> = found.iter().flatten().copied().filter(|p| p.0 != p.1 && !theorem(p.0)).collect();
    defs.sort();
    let mut dirs = Dirs::new();
    let mut change: HashMap<u32, ((bool, bool), String)> = HashMap::new();
    let first = parallel(&defs, |&(a, b)| compare(&lib, &k, &Dirs::new(), a, b).is_none());
    std::thread::scope(|s| std::thread::Builder::new().stack_size(1 << 30).spawn_scoped(s, || {
        // From below: what a definition rests on is judged before it.
        for (&(a, b), same) in defs.iter().zip(first) {
            if same && !part(2 * a as usize).iter().chain(part(2 * a as usize + 1)).any(|d| dirs.contains_key(d)) { continue; }
            if let Some(c) = compare(&lib, &k, &dirs, a, b) {
                dirs.insert(a, c.0);
                change.insert(a, c);
            }
        }
    }).unwrap().join().unwrap());

    eprintln!("definitions done, {} changed", dirs.len());
    let answers = parallel(&found, |p| {
        let &Some((a, b)) = p else { return ("open", "not in the export".to_string(), String::new()) };
        if a == b { return ("yes", "the same constant".into(), String::new()); }
        if !theorem(a) || !theorem(b) {
            return match change.get(&a) {
                None if theorem(a) != theorem(b) => ("no", "a theorem and a definition".into(), String::new()),
                None => ("yes", "same definition".into(), String::new()),
                Some(((up, down), w)) => match (up, down) {
                    (true, _) => ("yes", format!("says more: {w}"), String::new()),
                    (_, true) if lib.ctors.contains_key(&a) => ("yes", format!("structure that asks for less: {w}"), String::new()),
                    (_, true) => ("no", format!("says less: {w}"), String::new()),
                    _ if w.starts_with("rests on") || w.starts_with("too much") => ("open", w.clone(), String::new()),
                    _ => ("no", w.clone(), String::new()),
                },
            };
        }
        let near: Dirs = if part(2 * a as usize).iter().any(|d| dirs.contains_key(d)) { dirs.clone() } else { Dirs::new() };
        // The table replaces definitions everywhere at once, so the theorem is judged with them replaced; what that hides goes into the notes.
        let mut r = covers(&lib, &k, &Dirs::new(), a, b);
        if r.verdict == Verdict::Yes && !near.is_empty() { let s = covers(&lib, &k, &near, a, b); if s.verdict != Verdict::Yes { r.notes.push(format!("only if replaced too: {}", s.reason)); } }
        (match r.verdict { Verdict::Yes => "yes", Verdict::No => "no", Verdict::Open => "open" }, r.reason, r.notes.join("; "))
    });

    eprintln!("answers done");
    // Who uses B: all, and those that stay.
    let file_of: HashMap<String, String> = std::fs::read_to_string(files)?.lines().filter_map(|l| { let mut f = l.split('\t'); let (_, file, _, _, _, n) = (f.next()?, f.next()?, f.next()?, f.next()?, f.next()?, f.next()?); Some((n.to_string(), file.to_string())) }).collect();
    let goes: HashSet<&str> = rows.iter().flat_map(|r| [r[0], r[1]]).collect();
    let want: HashSet<u32> = found.iter().flatten().map(|p| p.1).collect();
    let mut uses: HashMap<u32, HashSet<&str>> = HashMap::new();
    for i in 0..pack.decls() as usize {
        for d in part(2 * i).iter().chain(part(2 * i + 1)) {
            if !want.contains(d) { continue; }
            // A helper that Lean made counts as its parent.
            let mut n = plain(&names[i]);
            while !file_of.contains_key(n) { let Some(k) = n.rfind('.') else { break }; n = &n[..k]; }
            uses.entry(*d).or_default().insert(n);
        }
    }
    let mut t = String::from("answer\tA\tB\treason\tnotes\tcallers\tstay\tsome that stay\tfile of B\n");
    let mut count: HashMap<(&str, &str), usize> = HashMap::new();
    for ((r, p), (v, reason, notes)) in rows.iter().zip(&found).zip(&answers) {
        let u = p.and_then(|p| uses.get(&p.1));
        let all = u.map_or(0, HashSet::len);
        let mut stay: Vec<&str> = u.into_iter().flatten().copied().filter(|n| !goes.contains(n)).collect();
        stay.sort();
        let file = file_of.get(r[1]).map_or("", String::as_str);
        writeln!(t, "{v}\t{}\t{}\t{reason}\t{notes}\t{all}\t{}\t{}\t{file}", r[0], r[1], stay.len(), stay[..stay.len().min(3)].join(" "))?;
        let kind = p.map_or("?", |p| if theorem(p.0) { "theorem" } else { "definition" });
        *count.entry((kind, v)).or_default() += 1;
    }
    std::fs::write(out, t)?;
    let mut count: Vec<_> = count.into_iter().collect();
    count.sort();
    for ((k, v), n) in count { println!("{k} {v} {n}"); }
    let mut c: Vec<String> = change.iter().map(|(a, c)| format!("{}\t{:?}\t{}\n", names[*a as usize], c.0, c.1)).collect();
    c.sort();
    std::fs::write(out.with_extension("changed"), c.concat())?;
    println!("changed definitions {}", c.len());

    eprintln!("callers done");
    // The same terms without renaming: where each statement speaks of an odd prime or of a definition that changes.
    let own = Lib { pack: &pack, row: lib.row.clone(), rename: HashMap::new(), ctors: lib.ctors.clone() };
    let rows = crate::positions::Rows { lib: &own, k: &k, cites, ends, known: Default::default() };
    let text: HashMap<&str, u32> = by_name.iter().map(|(n, v)| (n.as_str(), v[0])).collect();
    // The declaration in the text that a constant belongs to; none for a library's.
    let ours = |i: u32| -> Option<u32> {
        let mut n = plain(&names[i as usize]);
        if file_of.contains_key(n) { return Some(i); }
        while !file_of.contains_key(n) { n = &n[..n.rfind('.')?]; }
        text.get(n).copied()
    };
    let changed: HashSet<u32> = found.iter().flatten().filter(|p| change.contains_key(&p.0)).flat_map(|p| [p.0, p.1]).collect();
    let all: Vec<u32> = (0..pack.decls()).filter(|&i| pack.decl(i).kind != Kind::Ctor && file_of.contains_key(plain(&names[i as usize]))).collect();
    let t = crate::positions::table(&rows, &names, all, &ours, &changed, &|v| parallel(v, |&i| rows.row(i, &[])))?;
    std::fs::write(out.with_extension("positions"), t)?;
    Ok(())
}
