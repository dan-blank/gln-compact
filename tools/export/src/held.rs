//! A reason for every held declaration, and the lines held by each kind of reason. Each rule of `World::exact` is written as "`to` stays if all of `ask` stay";
//! the proved checker (`proof/order/Hold.lean`, program `held`) says whether the table holds exactly what these rules hold, each place by a reason that rests on
//! earlier ones, and reads in the text whether each written name can mean what it holds. Without its yes: an error.
use crate::Res;
use crate::compare::{last_part, sources};
use crate::order::Rows;
use crate::reasons::{everywhere, opened};
use crate::source::{Command, SourceFile, in_word};
use crate::words::{Edge, World};
use std::collections::{BTreeMap, HashSet};
use std::fmt::Write;
use std::path::Path;

/// Ways to hold, the surest first: a place gets a reason of a later way only if the earlier ways together do not hold it.
const WAYS: [&str; 11] = ["there anyway, or a line of a file that stays", "Lean's index", "name written in full", "name below a namespace around", "name below an opened namespace", "name, by `export` or an alias for all files",
    "x.foo, its type stays", "x.foo, no type known", "a tactic could find it", "instance or simp, its heading stays", "may work unseen"];
/// A name that only the loose rule for `open` finds (`Words.loose_too_much`), and one that no rule explains.
const LOOSE: u8 = 11;
const NONE: u8 = 12;

struct Text { file: SourceFile, opens: HashSet<String>, made: HashSet<String>, around: HashSet<String> }

impl Text {
    fn new(file: SourceFile) -> Text {
        let opens = opened(&file);
        let made = file.items.iter().filter(|i| i.command == Command::Context).map(|i| &file.text[i.start..i.end]).filter(|t| t.trim_start().starts_with("p2m_")).flat_map(|t| t.split('"').skip(1).step_by(2)).flat_map(str::split_whitespace).map(str::to_string).collect();
        let spaces = file.items.iter().flat_map(|i| i.names.iter().filter_map(|n| n.rsplit_once('.')).map(|n| n.0).chain([i.space.as_str()]));
        let around = spaces.flat_map(|s| s.match_indices('.').map(|m| &s[..m.0]).chain([s]).collect::<Vec<_>>()).filter(|s| !s.is_empty()).map(str::to_string).collect();
        Text { file, opens, made, around }
    }

    /// Whether an `open` of this file can open `rest` as Lean looks for namespaces (`Words.Opened`). What our own commands open is not judged: yes.
    fn opened(&self, rest: &str) -> bool {
        let ends = std::iter::successors(Some(rest), |n| n.split_once('.').map(|s| s.1));
        ends.filter(|y| self.opens.contains(*y)).any(|y| { let before = rest[..rest.len() - y.len()].trim_end_matches('.'); before.is_empty() || self.made.contains(y) || self.around.contains(before) || self.opened(before) })
    }

    /// The way a name is meant, and the row for the checker without the first two columns.
    fn name(&self, by: usize, at: usize, names: &[String], all: &HashSet<&str>) -> (u8, Option<String>) {
        let (item, text) = (&self.file.items[by], &self.file.text[at..]);
        let run = &text[..text.find(|c| !in_word(c) && c != '.').unwrap_or(text.len())];
        let skip = if run.starts_with("_root_.") { 7 } else { run.len() - run.trim_start_matches('.').len() };
        let own = item.names.first().and_then(|n| n.rsplit_once('.')).map_or(item.space.as_str(), |n| n.0);
        let mut best = (NONE, None);
        for (end, _) in run[skip..].match_indices('.').map(|m| (m.0 + skip, 0)).chain([(run.len(), 0)]) {
            let path = &run[skip..end];
            for name in names.iter().filter(|n| last_part(n) == last_part(path)) {
                let Some(rest) = name.strip_suffix(path).filter(|r| r.is_empty() || r.ends_with('.')).map(|r| r.trim_end_matches('.')) else { continue };
                let space = [own, item.space.as_str()].into_iter().find(|s| s.strip_prefix(rest).is_some_and(|r| r.is_empty() || r.starts_with('.')));
                let open = || std::iter::successors(Some(rest), |n| n.split_once('.').map(|s| s.1)).find(|y| self.opens.contains(*y));
                let row = |space: &str, line: usize, y: &str| Some(format!("{}\t{name}\t{rest}\t{path}\t{space}\t{line}\t{y}", &run[..end]));
                let found = if rest.is_empty() { (2, row("", 0, "")) } else if skip == 7 { continue } else if let Some(s) = space { (3, row(s, 0, "")) } else if all.contains(rest) { (5, None) } else if let Some(y) = open() { (if self.opened(rest) { 4 } else { LOOSE }, self.line(y).and_then(|l| row("", l, y))) } else { continue };
                if found.0 < best.0 { best = found; }
            }
        }
        best
    }

    /// The byte where an `open` or `export` writes `y`.
    fn line(&self, y: &str) -> Option<usize> {
        let t = &self.file.text;
        t.match_indices(y).map(|m| m.0).find(|&k| {
            let from = ["open", "export", "p2m_"].iter().filter_map(|w| t[..k].rfind(w)).max();
            from.is_some_and(|f| !t[f..k].contains([':', '=', '-', '[']) && !t[..k].ends_with(|c| in_word(c) || c == '.') && !t[k + y.len()..].starts_with(|c| in_word(c) || c == '.'))
        })
    }
}

pub fn held(dump: &str, list: &str, repo: &str, revision: &str, work: &Path) -> Res {
    let t = std::time::Instant::now();
    let w = World::read(Path::new(dump), list)?;
    let mut files = sources(repo, revision)?;
    files.retain(|f| f.path != "Challenge.lean");
    if files.len() != w.files.len() || files.iter().zip(&w.files).zip(&w.items).any(|((a, b), i)| a.path != *b || a.items.len() != (i.1 - i.0) as usize) { return Err("the dump is of another text".into()) }
    let texts: Vec<Text> = files.into_iter().map(Text::new).collect();
    let all: HashSet<String> = { let f: Vec<&SourceFile> = texts.iter().map(|t| &t.file).collect(); f.iter().flat_map(|f| everywhere(std::slice::from_ref(*f))).map(str::to_string).collect() };
    let all: HashSet<&str> = all.iter().map(String::as_str).collect();
    let item = |i: u32| { let f = w.nodes[i as usize].file as usize; (f, (i - w.items[f].0) as usize) };
    let judge = |e: &Edge| { let ((f, by), (g, to)) = (item(e.by), item(e.to)); texts[f].name(by, e.at as usize, &texts[g].file.items[to].names, &all) };
    let way: Vec<u8> = w.edges.iter().map(|e| match e.how { 0 => NONE, 1 => 1, 2 => judge(e).0, 3 => if w.condition(e).is_some() { 6 } else { 7 }, _ => 8 }).collect();
    println!("[{:.0} s] {} places, {} edges", t.elapsed().as_secs_f32(), w.nodes.len(), w.edges.len());
    std::fs::create_dir_all(work)?;
    // Where the index knows the truth: how often it says that a name of each way is meant.
    if !w.truth.is_empty() {
        let mut c: BTreeMap<u8, [u32; 2]> = BTreeMap::new();
        for (e, &k) in w.edges.iter().zip(&way).filter(|(e, _)| matches!(e.how, 2..=4) && w.index[e.by as usize]) { let yes = w.truth.contains(&(e.by, e.to)); c.entry(k).or_default()[yes as usize] += 1; if yes && k >= LOOSE { println!("  {}\t@{}\t{}", w.files[w.nodes[e.by as usize].file as usize], e.at, w.nodes[e.to as usize].name); } }
        c.iter().for_each(|(k, [no, yes])| println!("way {k}: the index says it is meant {yes} of {}", no + yes));
        return Ok(());
    }

    // The rules. Places: the declarations and lines, then the files.
    let n = w.nodes.len();
    let (mut asks, mut to, mut level, mut edge): (Vec<Vec<u32>>, Vec<u32>, Vec<u8>, Vec<u32>) = Default::default();
    let mut rule = |a: Vec<u32>, q: usize, l: u8, e: usize| { asks.push(a); to.push(q as u32); level.push(l); edge.push(e as u32); };
    for (f, &(p, q)) in w.items.iter().enumerate() {
        if !w.nodes[p as usize].light { rule(vec![], n + f, 0, 0); }
        for i in p as usize..q as usize {
            let x = &w.nodes[i];
            if w.line(i) { rule(vec![(n + f) as u32], i, 0, 0); continue }
            rule(vec![i as u32], n + f, 0, 0);
            if !x.want { rule(vec![], i, 0, 0); } else if x.weak == 2 { rule(vec![], i, 10, 0); } else if x.weak == 1 { rule(w.heading(i).map(|t| t as u32).collect(), i, 9, 0); }
        }
    }
    let none = vec![false; n];
    for (k, e) in w.edges.iter().enumerate().filter(|(_, e)| e.how != 0) { let mut a = vec![e.by]; a.extend(w.missing(e, &none).map(|t| t as u32)); rule(a, e.to as usize, way[k], k); }
    let (places, rules) = (n + w.files.len(), to.len());
    let mut left: Vec<u32> = asks.iter_mut().map(|a| { a.sort_unstable(); a.dedup(); a.len() as u32 }).collect();
    let asks = Rows::new(asks.into_iter());
    let wakes = asks.turned(places);

    // The least set, way by way.
    let (mut why, mut rank, mut turn) = (vec![0u32; places], vec![0u32; places], 0u32);
    let mut ready: Vec<Vec<u32>> = vec![vec![]; NONE as usize + 1];
    (0..rules).filter(|&c| left[c] == 0).for_each(|c| ready[level[c] as usize].push(c as u32));
    let mut lines = [[0u64; 2]; NONE as usize + 1];
    let holder = |c: usize| { let b = &w.nodes[w.edges[edge[c] as usize].by as usize]; match (level[c], b.want, b.kind.as_str(), b.head.as_str(), b.proved) { (0 | 9 | 10, ..) => "-", (_, true, ..) => "an unused declaration that is held", (_, _, "context", "variable", _) => "variable line", (_, _, "context", ..) => "other line", (_, _, "meta", ..) => "notation", (.., true) => "used declaration, its term lacks it", _ => "used declaration, text changed" } };
    let mut by: BTreeMap<(u8, &str), [u64; 2]> = BTreeMap::new();
    for l in 0..=NONE as usize {
        while let Some(c) = ready[..=l].iter_mut().find_map(Vec::pop) {
            let q = to[c as usize] as usize;
            if why[q] != 0 { continue }
            turn += 1; why[q] = c + 1; rank[q] = turn;
            if q < n && w.nodes[q].want { let k = w.lines(q) as u64; for s in [&mut lines[level[c as usize] as usize], by.entry((level[c as usize], holder(c as usize))).or_default()] { s[0] += 1; s[1] += k; } }
            for &d in wakes.of(q as u32) { left[d as usize] -= 1; if left[d as usize] == 0 { ready[level[d as usize] as usize].push(d); } }
        }
    }
    let exact = w.exact(&|_, _| false, &|_| false);
    let other = (0..n).filter(|&i| exact[i] != (why[i] != 0)).count();
    println!("[{:.0} s] {rules} rules; held {} declarations, {} lines; goes {:?}; the older program says otherwise at {other}", t.elapsed().as_secs_f32(), lines.iter().map(|x| x[0]).sum::<u64>(), lines.iter().map(|x| x[1]).sum::<u64>(), w.gone(&exact));

    // TRAP=drop, early, extra: a table with one fault, which the checker must refuse.
    match std::env::var("TRAP").as_deref() {
        Ok("drop") => { let q = (0..n).rfind(|&i| why[i] != 0 && w.nodes[i].want).ok_or("nothing held")?; why[q] = 0; }
        Ok("early") => { let q = (0..n).rfind(|&i| why[i] != 0 && !asks.of(why[i] - 1).is_empty()).ok_or("nothing held")?; rank[q] = 0; }
        Ok("extra") => { let c = (0..rules).find(|&c| why[to[c] as usize] == 0).ok_or("nothing goes")?; why[to[c] as usize] = c as u32 + 1; rank[to[c] as usize] = turn + 1; }
        _ => {}
    }
    let mut out: Vec<u8> = Vec::new();
    { let mut put = |x: u32| out.extend(x.to_le_bytes()); let count: Vec<u32> = (0..rules as u32).map(|c| asks.of(c).len() as u32).collect();
      [places as u32, rules as u32, count.iter().sum()].into_iter().for_each(&mut put); let mut s = 0; put(0); for c in count { s += c; put(s); } for c in 0..rules as u32 { asks.of(c).iter().copied().for_each(&mut put); } for v in [&to, &why, &rank] { v.iter().copied().for_each(&mut put); } }
    std::fs::write(work.join("held.bin"), &out)?; drop(out);
    let (mut rows, mut table, mut unread, mut names) = (vec![], String::new(), 0, 0);
    let show = |i: u32| { let x = &w.nodes[i as usize]; format!("{}:{}\t{}", w.files[x.file as usize], x.first, if x.name.is_empty() { &x.head } else { x.name.split(' ').next().unwrap_or("") }) };
    for q in (0..n).filter(|&q| why[q] != 0 && w.nodes[q].want) {
        let c = why[q] as usize - 1; let l = level[c];
        let name = |l: u8| WAYS.get(l as usize).copied().unwrap_or(if l == LOOSE { "name, only by the loose rule for `open`" } else { "name, not explained" });
        write!(table, "{}\t{}\t{}\t{}", show(q as u32), w.lines(q), name(l), holder(c))?;
        if (1..9).contains(&l) || l >= LOOSE {
            let e = &w.edges[edge[c] as usize]; let f = w.nodes[e.by as usize].file as usize;
            write!(table, "\t{}\t{}", show(e.by), texts[f].file.text[..e.at as usize].matches('\n').count() + 1)?;
            if e.how == 2 { names += 1; match judge(e).1 { Some(r) => rows.push(format!("{}\t{}\t{r}\n", w.files[f], e.at)), None => unread += 1 } }
        }
        table.push('\n');
    }
    if std::env::var("TRAP").as_deref() == Ok("word") { let r = rows.last_mut().ok_or("no names")?; *r = r.replacen('\t', "\t1", 1); }
    rows.sort_unstable();
    std::fs::write(work.join("held.tsv"), table)?; std::fs::write(work.join("names.tsv"), rows.concat())?;
    println!("[{:.0} s] reasons that are written names: {names}, not given to the checker (`export` for all files, «»): {unread}", t.elapsed().as_secs_f32());
    let checker = std::env::var("HELD").map_err(|_| "HELD=the checker, proof/order/build/held")?;
    let yes = std::process::Command::new(checker).arg(work.join("held.bin")).arg(work.join("names.tsv")).arg(repo).status()?.success();
    println!("[{:.0} s] checker: {}", t.elapsed().as_secs_f32(), if yes { "yes" } else { "NO" });
    if !yes || other > 0 { return Err("the reasons are not proved".into()) }

    let base = w.gone(&exact).1; let mut kinds = String::from("way\tdeclarations that need it beyond the surer ways\tlines\tlines that fall if this way holds nothing\n");
    for l in 1..=NONE { let free = w.gone(&w.exact(&|k, _| way[k] == l, &|i| (l, w.nodes[i].weak) == (9, 1) || (l, w.nodes[i].weak) == (10, 2))).1 - base; writeln!(kinds, "{l} {}\t{}\t{}\t{free}", WAYS.get(l as usize).unwrap_or(&if l == LOOSE { "loose `open`" } else { "not explained" }), lines[l as usize][0], lines[l as usize][1])?; }
    for ((l, h), [d, k]) in by { writeln!(kinds, "{l}\t{h}\t{d}\t{k}")?; }
    std::fs::write(work.join("kinds.tsv"), &kinds)?; print!("{kinds}");
    if let Ok(p) = std::env::var("ONLY") { let g = w.exact(&|k, _| way[k] >= LOOSE, &|_| false); std::fs::write(p, (0..n).filter(|&i| w.nodes[i].want && !g[i]).map(|i| { let x = &w.nodes[i]; format!("{}\t{}\n", w.files[x.file as usize], if x.name.is_empty() { format!("line {}", x.first) } else { x.name.clone() }) }).collect::<String>())?; }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The way `foo` in the last line means `name`, with these lines above.
    fn way(lines: &str, name: &str) -> u8 {
        let t = Text::new(crate::source::read("A.lean", format!("{lines}\ntheorem t : p := by simp [foo]\n")));
        let (by, at) = (t.file.items.len() - 1, t.file.text.rfind("foo").unwrap());
        t.name(by, at, &[name.to_string()], &HashSet::from(["Z.All"])).0
    }

    #[test]
    fn what_open_can_open() {
        for (lines, name, want) in [("", "foo", 2), ("namespace A.B", "A.foo", 3), ("open A", "A.foo", 4), ("open A\nopen B", "A.B.foo", 4), ("open A B", "A.B.foo", 4), ("namespace A\nopen B", "A.B.foo", 4), ("namespace A\nend A\nopen B", "A.B.foo", 4), ("open B", "A.B.foo", LOOSE),
            ("theorem A.s : p := a\nopen B", "A.B.foo", 4), ("p2m_open \"B\"", "A.B.foo", 4), ("", "Z.All.foo", 5), ("open B", "A.C.foo", NONE)] {
            assert_eq!(way(lines, name), want, "{lines} {name}");
        }
    }
}
