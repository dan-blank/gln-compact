//! `join`: several lists of things that go, each safe alone, before they are made one text. Model and proof: `Join.lean` (`join`, `alone_not_together`, `order_free`).
//! (1) Does anything that stays ask for something that goes? Asked of the tables of `hold`. (2) Do two edits write one line in different ways? A list takes lines.
//! (3) Does a line that an edit writes hold a word that is the name of something that goes? The tables were made before that line and do not know it.
//! Each case is counted once: fine and why, a fault, or not judged. A case not judged is never a yes: the command says yes only if there is none.
use crate::Res;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fmt::Write as _;
use std::io::{BufRead, Read};
use std::path::Path;

/// Lines whose words are the name of a file, a section or a namespace that they make themselves: never a declaration (the same list as in `World::read`).
/// `p2m_open` writes full names and is never an error (`opens.rs`).
const LABEL: [&str; 10] = ["namespace", "end", "section", "noncomputable", "import", "public", "module", "set_option", "p2m_open", "p2m_open_scoped"];

/// Lines whose words Lean looks up when it reads them, so its index has them.
const READ: [&str; 4] = ["variable", "attribute", "include", "omit"];

/// One edit: what stands for a line of the old text (`None`: nothing), and what is put before a line.
#[derive(Default)]
struct Edit { lines: HashMap<u32, Option<String>>, before: HashMap<u32, String> }

/// Old text against new, by `diff`: "3,5c3", "7d6", "2a3,4".
fn edit(old: &Path, new: &Path) -> Res<Edit> {
    let run = std::process::Command::new("diff").arg("--").args([old, new]).output()?;
    if run.status.code().is_none_or(|c| c > 1) { return Err(format!("diff {} {}: {}", old.display(), new.display(), String::from_utf8_lossy(&run.stderr)).into()) }
    let (mut e, mut at) = (Edit::default(), (0, false));
    for l in String::from_utf8(run.stdout)?.lines() {
        if let Some(t) = l.strip_prefix("> ") {
            let to = if at.1 { e.before.entry(at.0).or_default() } else { e.lines.get_mut(&at.0).unwrap().get_or_insert_default() };
            to.push_str(t);
            to.push('\n');
        } else if l.starts_with(|c: char| c.is_ascii_digit()) {
            let k = l.find(['a', 'c', 'd']).ok_or("diff: a line not understood")?;
            let mut n = l[..k].split(',').map(str::parse::<u32>);
            let a = n.next().ok_or("diff")??;
            let b = n.next().transpose()?.unwrap_or(a);
            if &l[k..k + 1] == "a" { at = (a + 1, true) } else { (a..=b).for_each(|i| _ = e.lines.insert(i, None)); at = (a, false); }
        }
    }
    Ok(e)
}

fn walk(at: &Path, root: &Path, out: &mut Vec<String>) -> Res {
    for e in std::fs::read_dir(at)? {
        let p = e?.path();
        if p.is_dir() { walk(&p, root, out)? } else if p.extension().is_some_and(|x| x == "lean") { out.push(p.strip_prefix(root)?.to_str().ok_or("a path that is no text")?.into()) }
    }
    Ok(())
}

/// The words of a line, with their dots, without its comment.
fn words(l: &str) -> impl Iterator<Item = &str> {
    l.split("--").next().unwrap_or("").split(|c: char| !(c.is_alphanumeric() || matches!(c, '_' | '\'' | '.' | '!' | '?' | '₀'..='₉'))).map(|w| w.trim_matches('.')).filter(|w| !w.is_empty())
}

/// One number for a whole text: the path and the text of every Lean file, sorted.
fn sum(root: &Path) -> Res<String> {
    use std::hash::{DefaultHasher, Hash, Hasher};
    let (mut fs, mut h) = (vec![], DefaultHasher::new());
    walk(root, root, &mut fs)?;
    fs.sort_unstable();
    for f in fs { f.hash(&mut h); std::fs::read(root.join(&f))?.hash(&mut h); }
    Ok(format!("{:016x}", h.finish()))
}

/// `mark KIND LIST TEXT [CHECK]`: writes LIST.kind. `takes`: removes only what nothing asks for; such lists join freely. `relies`: rests on a stand-in that must stay and
/// mean the same (second names, import lines, merges, a changed statement); CHECK is run as CHECK NEW LIST on the joined text and says yes by exit 0.
pub fn mark(kind: &str, list: &str, text: &str, check: Option<&str>) -> Res {
    if !["takes", "relies"].contains(&kind) || check.is_some() && kind == "takes" { return Err("the kind is `takes`, or `relies` and its CHECK".into()) }
    Ok(std::fs::write(format!("{list}.kind"), format!("{kind}\t{}{}\n", sum(Path::new(text))?, check.map_or(String::new(), |c| format!("\t{c}"))))?)
}

struct Place { file: u32, first: u32, last: u32, label: bool, open: bool, plain: bool, class: bool, line: bool, read: bool, terms: bool, index: bool }

/// ARGS: a file with rows FILE<tab>NAME or FILE<tab>line N is a list; `--away=FILE`: files that go whole, a path per line; `--text=DIR`: the old text;
/// `--new=DIR`: the finished text, where a line that asks may be gone; `--edit=NAME=DIR`: files as an edit writes them, only those it changes. OUT: every fault and every case not judged.
pub fn join(dump: &str, out: &str, args: &[&str]) -> Res {
    let (mut lists, mut away, mut old, mut new, mut opens, mut edits) = (vec![], HashSet::new(), None, None, None, vec![]);
    for a in args {
        if let Some(f) = a.strip_prefix("--away=") { away.extend(std::fs::read_to_string(f)?.lines().map(String::from)) }
        else if let Some(d) = a.strip_prefix("--text=") { old = Some(Path::new(d)) }
        else if let Some(d) = a.strip_prefix("--new=") { new = Some(Path::new(d)) }
        else if let Some(p) = a.strip_prefix("--opens=") { opens = Some(p) }
        else if let Some(e) = a.strip_prefix("--edit=") { edits.push(e.split_once('=').ok_or("--edit=NAME=DIR")?) }
        else if a.starts_with("--") { return Err(format!("join: what is {a}?").into()) }
        else { lists.push(*a) }
    }
    let mut rows: HashSet<(String, String)> = HashSet::new();
    let mut takes: Vec<&str> = vec![];
    let sums = [old, if lists.is_empty() { None } else { new }].map(|d| d.map(sum).transpose());
    let [was, is] = sums; let (was, is) = (was?, is?);
    let (mut fine, mut fault, mut open): (BTreeMap<&str, u64>, BTreeMap<&str, u64>, BTreeMap<&str, u64>) = Default::default();
    let mut table = String::new();
    let mut relies = vec![];
    for l in lists {
        let k = std::fs::read_to_string(format!("{l}.kind")).map_err(|_| format!("{l} does not say its kind: export mark takes|relies {l} TEXT [CHECK]"))?;
        let k: Vec<&str> = k.trim_end().split('\t').collect();
        let of = Some(k.get(1).copied().ok_or("a .kind file without a sum")?.to_string());
        if of != was && !(k[0] == "relies" && of == is) { return Err(format!("{l} is of another text (sum {}, --text {was:?})", k[1]).into()) }
        match k[0] { "takes" => takes.push(l), "relies" => relies.push((l, k.get(2).map(|c| c.to_string()))), x => return Err(format!("{l}: what kind is {x}?").into()) }
    }
    for l in &takes {
        for r in std::fs::read_to_string(l)?.lines() { let (f, n) = r.split_once('\t').ok_or_else(|| format!("{l}: no row: {r}"))?; rows.insert((f.into(), n.into())); }
    }
    // What a `relies` list rests on: rows FILE<tab>NAME<tab>FILE OF THE STAND-IN<tab>STAND-IN. That it means the same only its own check can say, on the joined text.
    let mut rest: Vec<(String, String)> = vec![];
    for (l, _) in &relies { for r in std::fs::read_to_string(l)?.lines() { let w: Vec<&str> = r.split('\t').collect(); if let [_, _, f, n, ..] = w[..] { rest.push((f.into(), n.into())); } } }
    let touched: HashSet<String> = rows.iter().chain(&rest).map(|k| k.0.clone()).collect();

    // The places of the text, and which of them go: by the name, else by the address. An example or an instance without a name has only its first line.
    let (mut files, mut places, mut gone): (Vec<String>, Vec<Place>, Vec<bool>) = Default::default();
    let mut by_name: HashMap<(u32, String), Vec<u32>> = HashMap::new();
    let mut by_line: HashMap<(u32, u32), Vec<u32>> = HashMap::new();
    let mut names: HashMap<u32, String> = HashMap::new();
    for l in std::io::BufReader::with_capacity(1 << 20, std::fs::File::open(Path::new(dump).join("nodes.tsv"))?).lines() {
        let l = l?;
        let w: Vec<&str> = l.split('\t').collect();
        if w.len() < 14 || w[0].parse() != Ok(places.len()) { return Err(format!("nodes.tsv is cut off or damaged at row {}", places.len()).into()) }
        if files.last().is_none_or(|f| f != w[1]) { files.push(w[1].into()); }
        let (f, i, line) = (files.len() as u32 - 1, places.len() as u32, w[7] == "context");
        places.push(Place { file: f, first: w[2].parse()?, last: w[3].parse()?, label: line && LABEL.contains(&w[12]), open: line && w[12] == "open", class: matches!(w[7], "structure" | "inductive" | "class"),
            plain: crate::words::plain(w[13]), line, read: !line || READ.contains(&w[12]), terms: w[9] == "1", index: w[10] == "1" });
        gone.push(away.contains(w[1]));
        let listed = touched.contains(w[1]);
        if (listed || gone[i as usize]) && !w[11].is_empty() { names.insert(i, w[11].into()); }
        if listed {
            by_line.entry((f, places[i as usize].first)).or_default().push(i);
            w[11].split(' ').filter(|n| !n.is_empty()).for_each(|n| by_name.entry((f, n.into())).or_default().push(i));
        }
    }
    let number: HashMap<&str, u32> = files.iter().enumerate().map(|(i, f)| (f.as_str(), i as u32)).collect();
    let mut keys: Vec<(String, String)> = rows.into_iter().collect();
    keys.sort_unstable();
    for (f, n) in keys {
        let (mut hit, mut how) = (vec![], "row found by its name");
        if let Some(&k) = number.get(f.as_str()) {
            if let Some(line) = n.strip_prefix("line ") {
                how = "row without a name, found by its first line";
                hit = line.parse().ok().and_then(|x: u32| by_line.get(&(k, x))).into_iter().flatten().copied().filter(|&i| !places[i as usize].line && !names.contains_key(&i)).collect();
            } else {
                // Every name of a row must be there, and all in one declaration.
                let mut all: Option<HashSet<u32>> = None;
                for x in n.split(' ') { let s: HashSet<u32> = by_name.get(&(k, x.into())).into_iter().flatten().copied().collect(); all = Some(match all { None => s, Some(a) => a.intersection(&s).copied().collect() }); }
                hit = all.unwrap_or_default().into_iter().collect();
                if n.contains(' ') { how = "row with several names, all of one declaration"; }
            }
        }
        // Two declarations of one name in one file (one below `private`): which one the row means is not known.
        if hit.len() == 1 { gone[hit[0] as usize] = true; *fine.entry(how).or_default() += 1; }
        else { let why = if hit.is_empty() { "row that is not in the table" } else { "row that means several places" }; *open.entry(why).or_default() += 1; writeln!(table, "not judged\t{why}\t{f}\t{n}")?; }
    }
    for (f, n) in &rest {
        let hit: Vec<u32> = number.get(f.as_str()).and_then(|&k| by_name.get(&(k, n.clone()))).cloned().unwrap_or_default();
        if hit.is_empty() || hit.iter().any(|&i| gone[i as usize]) { *fault.entry("a stand-in that goes, or is not there").or_default() += 1; writeln!(table, "stand-in\t{f}\t{n}")?; } else { *fine.entry("a stand-in that stays").or_default() += 1; }
    }
    println!("order: 1. {} lists that only take, as one text: {}", takes.len(), takes.join(" "));
    for (k, (l, check)) in relies.iter().enumerate() {
        println!("order: {}. {l}, then its check on that text: {}", k + 2, check.as_deref().unwrap_or("NONE"));
        match (check, new) {
            (Some(c), Some(d)) => if std::process::Command::new(c).arg(d).arg(l).stdout(std::process::Stdio::null()).status()?.success() { *fine.entry("a list that relies, its own check says yes on the joined text").or_default() += 1 } else { *fault.entry("a list that relies, its own check says no on the joined text").or_default() += 1; writeln!(table, "check\t{l}\t{c}")?; },
            _ => *open.entry("a list that relies, not checked on the joined text (--new, or no CHECK in its .kind)").or_default() += 1,
        }
    }
    drop((by_name, by_line));
    names.retain(|i, _| gone[*i as usize]);

    // A file whose declarations all go: whether its other lines go too is not known before the text is made.
    let mut left = vec![(false, false); files.len()];
    places.iter().zip(&gone).filter(|x| !x.0.line).for_each(|(p, &g)| { let x = &mut left[p.file as usize]; if g { x.0 = true } else { x.1 = true } });
    let mut texts: HashMap<u32, (Vec<String>, HashSet<String>)> = HashMap::new();
    let mut away_now = |b: &Place| -> Res<bool> {
        let (Some(old), Some(new)) = (old, new) else { return Ok(false) };
        if let std::collections::hash_map::Entry::Vacant(e) = texts.entry(b.file) {
            let f = &files[b.file as usize];
            let there = match std::fs::read_to_string(new.join(f)) { Ok(t) => t.lines().map(String::from).collect(), Err(x) if x.kind() == std::io::ErrorKind::NotFound => HashSet::new(), Err(x) => return Err(x.into()) };
            e.insert((std::fs::read_to_string(old.join(f))?.lines().map(String::from).collect(), there));
        }
        let (a, t) = &texts[&b.file];
        Ok(!t.contains(a.get(b.first as usize - 1).ok_or("the text and the tables are not of one commit")?))
    };

    // What stays asks: one case is a word (or an answer of Lean's index) at one place of the text for one thing that goes.
    let name = |i: u32| names.get(&i).cloned().unwrap_or_else(|| format!("line {}", places[i as usize].first));
    let mut h = std::io::BufReader::with_capacity(20 << 16, std::fs::File::open(Path::new(dump).join("edges.bin"))?);
    // First which declarations that go name in their heading a type that goes: what a tactic finds by them needs that type.
    let mut headless: HashSet<u32> = HashSet::new();
    let mut buf = vec![0u8; 20 << 16];
    loop {
        let mut k = 0;
        while k < buf.len() { let n = h.read(&mut buf[k..])?; if n == 0 { break } k += n; }
        for c in buf[..k].chunks_exact(20).filter(|c| c[15] & 5 == 5 && c[12] < 3) {
            let u = |k: usize| u32::from_le_bytes(c[k..k + 4].try_into().unwrap());
            if gone.get(u(4) as usize) == Some(&true) && places[u(4) as usize].class && gone.get(u(0) as usize) == Some(&true) { headless.insert(u(0)); }
        }
        if k < buf.len() { break }
    }
    std::io::Seek::rewind(&mut h)?;
    let opened = match (opens, new) { (Some(p), Some(d)) => { let c = std::process::Command::new(p).arg(d).stdout(std::process::Stdio::null()).status()?.code(); if c == Some(1) { *fault.entry("an `open` in the new text names nothing (--opens)").or_default() += 1; } Some(c == Some(0)) } (Some(_), None) => return Err("--opens needs --new".into()), _ => None };
    let mut look: BTreeMap<String, BTreeMap<&str, u64>> = BTreeMap::new();
    let (mut needs, mut quiet) = (0u64, 0u64);
    loop {
        let mut k = 0;
        while k < buf.len() { let n = h.read(&mut buf[k..])?; if n == 0 { break } k += n; }
        if k % 20 != 0 { return Err("edges.bin is cut off".into()) }
        for c in buf[..k].chunks_exact(20) {
            let u = |k: usize| u32::from_le_bytes(c[k..k + 4].try_into().unwrap());
            let (by, to, at, how) = (u(0), u(4), u(8), c[12]);
            needs += 1;
            let (Some(b), Some(t)) = (places.get(by as usize), places.get(to as usize)) else { return Err("edges.bin and nodes.tsv are not of one run".into()) };
            if gone[by as usize] || !gone[to as usize] { quiet += 1; continue }
            let (silent, more, with) = (c[14], c[15], u(16));
            let rule = match how {
                1 => None,
                2 | 3 if b.label => Some("a line that names a file, a section or the namespace it makes"),
                // The term of a proof does not show a definition, a word in `[..]` or in a default (`silent`): there only the index counts.
                2 | 3 if b.terms && silent == 0 => Some("only a word; the finished term is known and does not name it"),
                2 | 3 if b.index && b.read && !b.open => Some("only a word; Lean's index knows this file and gives the word no such meaning"),
                2 | 3 if !b.line && more & 2 != 0 => Some("only a word; a declaration of a nearer namespace is meant (`hold`)"),
                3 if gone.get(with as usize) == Some(&true) => Some("x.foo, and the type that it belongs to goes too (`hold`)"),
                4 if t.plain && headless.contains(&to) => Some("a `simp` theorem or instance whose statement names a type that goes too (`hold`)"),
                _ => None,
            };
            if let Some(why) = rule { *fine.entry(why).or_default() += 1; continue }
            if away_now(b)? { *fine.entry("asks, but its line is gone from the new text too").or_default() += 1; continue }
            let (what, why, short) = match how {
                1 if b.line && left[b.file as usize] == (true, false) && new.is_none() => ("not judged", "a line in a file whose declarations all go: does it go too? (--new)", "line"),
                1 => ("asks", "asks for it, by Lean's index", "index"),
                4 => ("not judged", "a tactic could find it, in a declaration without a term: a compile", "tactic"),
                _ if b.open => {
                    let f = &files[b.file as usize];
                    // `open A (x)`, `hiding x`, `renaming x → y` ask for x itself, and `opens.sh` is silent on those.
                    let named = match old { Some(d) => { let s = std::fs::read_to_string(d.join(f))?; let s = s.get(..at as usize).ok_or("the text and the tables are not of one commit")?; let s = &s[s.rfind("open").unwrap_or(0)..]; s.contains(['(']) || s.contains("hiding") || s.contains("renaming") } None => true };
                    match (named, &opened) {
                        (false, Some(true)) => { *fine.entry("a line `open`: every namespace opened in the new text is there (--opens)").or_default() += 1; continue }
                        (true, _) => ("not judged", "a name in brackets, `hiding` or `renaming` of an `open`", "open name"),
                        _ => ("not judged", "a line `open`: another file may give the same (--text, --new, --opens)", "open"),
                    }
                }
                3 => ("not judged", "x.foo, the type of x not known: Lean's index or a compile", "x.foo"),
                _ => ("not judged", "a word that could be its name: Lean's index or a compile", "word"),
            };
            *(if what == "asks" { &mut fault } else { &mut open }).entry(why).or_default() += 1;
            if what != "asks" { *look.entry(files[b.file as usize].clone()).or_default().entry(short).or_default() += 1; }
            writeln!(table, "{what}\t{short}\t{}\tline {}\tbyte {at}\t{}\t{}", files[b.file as usize], b.first, files[t.file as usize], name(to))?;
        }
        if k < buf.len() { break }
    }

    // The lines.
    if !edits.is_empty() {
        let root = old.ok_or("--edit needs --text")?;
        let mut last: HashMap<&str, Vec<u32>> = HashMap::new();
        names.iter().for_each(|(&i, n)| n.split(' ').for_each(|n| last.entry(n.rsplit('.').next().unwrap()).or_default().push(i)));
        let mut all: BTreeMap<String, Edit> = BTreeMap::new();
        for (_, p) in places.iter().enumerate().filter(|x| gone[x.0]) { let e = all.entry(files[p.file as usize].clone()).or_default(); (p.first..=p.last).for_each(|n| _ = e.lines.insert(n, None)); }
        let mut works = vec![("the lists", all)];
        for (n, d) in &edits {
            let (mut fs, mut e) = (vec![], BTreeMap::new());
            walk(Path::new(d), Path::new(d), &mut fs)?;
            for f in fs { let from = root.join(&f); let x = edit(if from.exists() { &from } else { Path::new("/dev/null") }, &Path::new(d).join(&f))?; e.insert(f, x); }
            for (f, x) in &e {
                let mut lines: Vec<(u32, &str)> = x.lines.iter().filter_map(|(k, v)| Some((*k, v.as_deref()?))).chain(x.before.iter().map(|(k, v)| (*k, v.as_str()))).collect();
                lines.sort_unstable();
                for (k, w) in lines.iter().flat_map(|(k, t)| t.lines().flat_map(words).map(move |w| (k, w))) {
                    // `A.b` can mean `X.A.b`; and `h.b` any `Y.b`, whatever `h` is.
                    match last.get(w.rsplit('.').next().unwrap()) {
                        Some(v) => { *open.entry("a word in a new line that could mean something that goes").or_default() += 1; writeln!(table, "not judged\tnew word\t{f}\tline {k}\t{w}\t{}\t{}", files[places[v[0] as usize].file as usize], name(v[0]))?; }
                        None => *fine.entry("a word in a new line that is no name of anything that goes").or_default() += 1,
                    }
                }
            }
            works.push((n, e));
        }
        for (i, (a, x)) in works.iter().enumerate() {
            for ((b, y), (f, x)) in works[i + 1..].iter().flat_map(|w| x.iter().map(move |x| (w, x))) {
                let Some(y) = y.get(f) else { continue };
                *fine.entry("a file that two edits touch, all its lines compared").or_default() += 1;
                let mut two: Vec<String> = x.lines.iter().filter(|(k, v)| y.lines.get(k).is_some_and(|w| w != *v)).map(|x| format!("line {}", x.0)).collect();
                two.extend(x.before.iter().filter(|(k, v)| y.before.get(k).is_some_and(|w| w != *v)).map(|x| format!("before line {}", x.0)));
                two.sort_unstable();
                for k in two { *fault.entry("a line that two edits write differently").or_default() += 1; writeln!(table, "two texts\t{a} and {b}\t{f}\t{k}")?; }
            }
        }
    }
    std::fs::write(out, table)?;
    // The short list for a compile or a person: a file a line, the most cases first.
    let mut look: Vec<(u64, String)> = look.into_iter().map(|(f, m)| (m.values().sum(), format!("{f}\t{}", m.iter().map(|(k, n)| format!("{k} {n}")).collect::<Vec<_>>().join(", ")))).collect();
    look.sort_by(|a, b| b.0.cmp(&a.0).then(a.1.cmp(&b.1)));
    std::fs::write(format!("{out}.files"), look.iter().map(|x| format!("{}\n", x.1)).collect::<String>())?;
    println!("{} files to compile or to look at: {out}.files", look.len());
    println!("{} places, {} of them go; {needs} needs, {quiet} of them not from what stays to what goes", places.len(), gone.iter().filter(|x| **x).count());
    for (what, m) in [("fine", &fine), ("FAULT", &fault), ("NOT JUDGED", &open)] { for (k, v) in m { println!("{what}\t{v}\t{k}"); } }
    let sum = |m: &BTreeMap<&str, u64>| m.values().sum::<u64>();
    let (g, b, o) = (sum(&fine), sum(&fault), sum(&open));
    println!("{} cases judged, {o} not: {}", g + b, if b > 0 { "NO" } else if o > 0 { "NOT DECIDED" } else { "YES" });
    if b > 0 { return Err(format!("{b} faults: {out}").into()) }
    if o > 0 { eprintln!("{o} cases not judged: {out}"); std::process::exit(3) }
    Ok(())
}
