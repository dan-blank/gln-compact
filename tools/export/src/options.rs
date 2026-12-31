//! `export options`: does every command still see the option values it saw before? What the library of the file sets counts, before and after; `linter.*` does not.
//! The recursion depth is the one Lean really has (`scopes.rs`: no `end` brings the old one back).
use crate::{Res, git::Repo, lakefile::{Libraries, Opts}, scopes::{self, Kind}, source};
use std::{collections::{BTreeMap, HashMap, HashSet, VecDeque}, fmt::Write, fs, hash::{DefaultHasher, Hash, Hasher}, path::Path};

/// What Lean takes where nothing sets the option (4.34.1): saying it aloud is no difference. Others are told as `default`.
const DEFAULTS: [(&str, &str); 6] = [("maxRecDepth", "512"), ("maxHeartbeats", "200000"), ("synthInstance.maxHeartbeats", "20000"), ("maxSynthPendingDepth", "1"), ("autoImplicit", "true"), ("relaxedAutoImplicit", "true")];

/// A command that is not itself about scopes or options, with what it sees.
pub struct Seen { key: u64, named: bool, pub name: String, pub line: usize, state: usize }
pub struct Text { pub seen: Vec<Seen>, states: Vec<Opts> }

fn state(o: &Opts, depth: &str) -> Opts {
    let mut s: Opts = o.iter().filter(|(n, _)| !n.starts_with("linter.")).map(|(n, v)| (n.clone(), v.clone())).collect();
    s.insert("maxRecDepth".into(), depth.into());
    s.retain(|n, v| !DEFAULTS.contains(&(n, v))); s
}

pub fn read(text: &str, lib: &Opts) -> Result<Text, String> {
    let f = source::read("x.lean", text.to_string()); let cs = scopes::commands(&f)?;
    let (mut out, mut known) = (Text { seen: vec![], states: vec![] }, HashMap::new()); let (mut line, mut upto) = (1, 0);
    let r = scopes::walk(&cs, lib, &|_| false, &mut |c, _, o, depth| {
        if !matches!(c.kind, Kind::Other(_)) { return }
        let s = state(o, depth); let state = *known.entry(s.clone()).or_insert_with(|| { out.states.push(s); out.states.len() - 1 });
        line += text[upto..c.start].matches('\n').count(); upto = c.start;
        let i = f.items.partition_point(|i| i.start <= c.start).saturating_sub(1); let item = &f.items[i]; let code = &f.code[c.start..c.end];
        let mutual = code.split_whitespace().next() == Some("mutual");
        let own = if mutual { f.items.get(i + 1) } else { (c.end == item.end).then_some(item) }.and_then(|i| i.names.first());
        let mut h = DefaultHasher::new();
        match own { Some(n) => (mutual, n).hash(&mut h), None => f.text[c.start..c.end].split_whitespace().for_each(|w| w.hash(&mut h)) }
        let name = own.cloned().unwrap_or_else(|| code.split_whitespace().take(8).collect::<Vec<_>>().join(" ").chars().take(70).collect());
        out.seen.push(Seen { key: h.finish(), named: own.is_some(), name, line, state });
    });
    r.map_err(|(at, e)| format!("{} {e}", text[..at].matches('\n').count() + 1))?; Ok(out)
}

/// `lower`, `higher` for limits (0: none), else `other`.
fn way(n: &str, a: &str, b: &str) -> &'static str {
    let d = |v: &str| if v == "default" { DEFAULTS.iter().find(|x| x.0 == n).map_or("", |x| x.1).to_string() } else { v.to_string() };
    let limit = |v: &str| d(v).parse::<u64>().ok().map(|x| if x == 0 && n.ends_with("Heartbeats") { u64::MAX } else { x });
    match (limit(a), limit(b)) { (Some(a), Some(b)) if a > b => "lower", (Some(_), Some(_)) => "higher", _ => "other" }
}

/// One row per option that differs: line now, command, option, before, after, way.
fn differ(a: (&Text, &Seen), b: (&Text, &Seen), rows: &mut Vec<String>) {
    let (x, y) = (&a.0.states[a.1.state], &b.0.states[b.1.state]); if x == y { return }
    let names: std::collections::BTreeSet<&String> = x.keys().chain(y.keys()).collect();
    for n in names {
        let v = |o: &Opts| o.get(n).cloned().unwrap_or("default".into()); let (p, q) = (v(x), v(y));
        if p != q { rows.push(format!("{}\t{}\t{n}\t{p}\t{q}\t{}", b.1.line, b.1.name, way(n, &p, &q))) }
    }
}

/// Pairs each command with itself before: a name with its name, everything else (`open ..`, `variable ..`) with the same text behind the same declaration.
/// If deletions left fewer of one kind than there were, one of them with the same options is enough. Then which of each stand alone.
pub fn compare(a: &Text, b: &Text) -> (Vec<String>, usize, Vec<usize>, Vec<usize>) {
    let count = |t: &Text| { let mut m: HashMap<u64, usize> = HashMap::new(); for s in t.seen.iter().filter(|s| s.named) { *m.entry(s.key).or_default() += 1 } m }; let (ca, cb) = (count(a), count(b));
    let places = |t: &Text| { let mut m: BTreeMap<(u64, u64), VecDeque<usize>> = BTreeMap::new(); let mut last = 0;
        for (i, s) in t.seen.iter().enumerate() { if s.named && ca.get(&s.key) == Some(&1) && cb.get(&s.key) == Some(&1) { last = s.key } m.entry((s.key, if s.named { 0 } else { last })).or_default().push_back(i) } m };
    let mut at = places(a); let (mut rows, mut new, mut both) = (vec![], vec![], 0);
    for (k, js) in places(b) {
        let was = at.entry(k).or_default(); let equal = was.len() == js.len();
        for j in js {
            let same = |i: &usize| a.states[a.seen[*i].state] == b.states[b.seen[j].state];
            let i = if equal { 0 } else { was.iter().position(same).unwrap_or(0) };
            match was.remove(i) { Some(i) => { both += 1; differ((a, &a.seen[i]), (b, &b.seen[j]), &mut rows) } None => new.push(j) }
        }
    }
    let mut gone: Vec<usize> = at.into_values().flatten().collect(); gone.sort(); (rows, both, gone, new)
}

/// BEFORE: a revision. AFTER: a revision, or a folder with the files that change (and `lakefile.toml` if that does). OUT.tsv: file, line now, command, option, before, after, way.
pub fn options(repo: &str, before: &str, after: &str, out: &str) -> Res {
    let repo = Repo { dir: repo.into() }; let lake = |r: &str| repo.git(&["show", &format!("{r}:lakefile.toml")]);
    let folder = Path::new(after).is_dir().then_some(Path::new(after)); let old = lake(before)?;
    let new = match folder { None => lake(after)?, Some(d) => match d.join("lakefile.toml") { p if p.exists() => fs::read_to_string(p)?, _ => old.clone() } };
    let (la, lb) = (Libraries::read(&old)?, Libraries::read(&new)?);
    let fa: HashMap<String, String> = repo.files(before)?.into_iter().collect(); let mut fb: HashMap<String, String> = match folder { None => repo.files(after)?.into_iter().collect(), Some(_) => fa.clone() };
    if let Some(d) = folder {
        let mut todo = vec![d.to_path_buf()];
        while let Some(p) = todo.pop() { for e in fs::read_dir(p)? { let p = e?.path(); if p.is_dir() { todo.push(p) } else if p.extension().is_some_and(|x| x == "lean") { fb.insert(p.strip_prefix(d)?.to_str().ok_or("a path that is no text")?.into(), String::new()); } } }
    }
    let same = |p: &String| fa.get(p).is_some_and(|x| fb.get(p) == Some(x)) && state(la.of(p).1, "") == state(lb.of(p).1, "");
    let pick = |f: &HashMap<String, String>| { let mut v: Vec<(String, String)> = f.iter().filter(|x| !same(x.0)).map(|(p, i)| (p.clone(), i.clone())).collect(); v.sort(); v };
    let (va, vb) = (pick(&fa), pick(&fb));
    let a: HashMap<&String, Result<Text, String>> = va.iter().map(|x| &x.0).zip(repo.read(&va, 4, |p, t| read(&t, la.of(p).1))?).collect();
    let b = match folder { None => repo.read(&vb, 4, |p, t| read(&t, lb.of(p).1))?, Some(d) => vb.iter().map(|x| Ok(read(&if x.1.is_empty() { fs::read_to_string(d.join(&x.0))? } else { repo.git(&["cat-file", "blob", &x.1])? }, lb.of(&x.0).1))).collect::<Res<Vec<_>>>()? };
    let (mut text, mut unread, mut both, mut moved, mut fresh, mut files) = (String::new(), 0, 0, 0, 0, HashSet::new());
    let mut alone: HashMap<u64, (&String, &Text, usize)> = HashMap::new(); let mut late = vec![]; let empty = Text { seen: vec![], states: vec![] }; let mut met = HashSet::new();
    for ((p, _), t) in vb.iter().zip(&b) {
        let t = match t { Ok(t) => t, Err(e) => { unread += 1; writeln!(text, "{p}\t{e}\t\t\t\tnot read")?; continue } };
        let was = match a.get(p) { Some(Ok(x)) => x, None => &empty, Some(Err(e)) => { unread += 1; writeln!(text, "{p}\t{e}\t\t\t\tnot read before")?; continue } };
        met.insert(p); let (rows, n, gone, new) = compare(was, t); both += n; if !rows.is_empty() { files.insert(p); }
        for r in rows { writeln!(text, "{p}\t{r}")? }
        for i in gone { if was.seen[i].named { alone.insert(was.seen[i].key, (p, was, i)); } }
        for j in new { if t.seen[j].named { late.push((p, t, j)) } }
    }
    for (p, t) in &a { if let (Ok(t), false) = (t, met.contains(p)) { for (i, s) in t.seen.iter().enumerate().filter(|x| x.1.named) { alone.insert(s.key, (p, t, i)); } } }
    for (p, t, j) in late { // moved to another file
        let Some((_, was, i)) = alone.get(&t.seen[j].key) else { fresh += 1; continue }; moved += 1; let mut rows = vec![]; differ((was, &was.seen[*i]), (t, &t.seen[j]), &mut rows);
        if !rows.is_empty() { files.insert(p); } for r in rows { writeln!(text, "{p}\t{r}")? }
    }
    fs::write(out, &text)?; let n = text.lines().count() - unread;
    println!("files compared {}, commands {both}, moved to another file {moved}, new names {fresh}, not read {unread}\nOTHER OPTIONS\t{n}\tin {} files", vb.len(), files.len());
    if n + unread > 0 { return Err(format!("{out}: not every command sees the options it saw").into()) } Ok(())
}

/// What each file of LIST gets from its library, one line per file, to compare with Lake's own answer.
pub fn of(lakefile: &str, list: &str) -> Res {
    let l = Libraries::read(&fs::read_to_string(lakefile)?)?; let mut s = String::new();
    for p in fs::read_to_string(list)?.lines() { let (n, o) = l.of(p); writeln!(s, "{p}\t{n}\t{}", o.iter().map(|(n, v)| format!("{n}={v}")).collect::<Vec<_>>().join(" "))? }
    print!("{s}"); Ok(())
}

#[cfg(test)]
mod traps {
    use super::*;
    fn lib(o: &[(&str, &str)]) -> Opts { o.iter().map(|x| (x.0.into(), x.1.into())).collect() }
    fn rows(a: &str, la: &[(&str, &str)], b: &str, lb: &[(&str, &str)]) -> Vec<String> { compare(&read(a, &lib(la)).unwrap(), &read(b, &lib(lb)).unwrap()).0 }
    #[test]
    fn options_that_differ() {
        let (deep, none) = (("maxSynthPendingDepth", "3"), [] as [String; 0]); let a = "theorem z : b := c\nset_option maxSynthPendingDepth 3 in\ntheorem a : b := c\n"; let b = "theorem z : b := c\ntheorem a : b := c\n";
        assert_eq!(rows(a, &[], b, &[]), ["2\ta\tmaxSynthPendingDepth\t3\tdefault\tlower"]); assert_eq!(rows(a, &[deep], b, &[deep]), none);
        assert_eq!(rows(b, &[deep], b, &[]).len(), 2); // only the library changes
        // an outer scope sets the same; nothing after it reads it; a linter; the default said aloud
        assert_eq!(rows("section\nset_option maxHeartbeats 9\nset_option maxHeartbeats 9 in\ntheorem a : b := c\nend\n", &[], "section\nset_option maxHeartbeats 9\ntheorem a : b := c\nend\n", &[]), none);
        assert_eq!(rows("theorem a : b := c\nset_option maxHeartbeats 9\n", &[], "theorem a : b := c\n", &[]), none);
        assert_eq!(rows("set_option linter.all false\nset_option maxHeartbeats 200_000\ntheorem a : b := c\n", &[], "theorem a : b := c\n", &[]), none);
        // the section goes and its option stays: it leaks out
        assert_eq!(rows("section\nset_option maxHeartbeats 9\ntheorem a : b := c\nend\ntheorem d : b := c\n", &[], "set_option maxHeartbeats 9\ntheorem a : b := c\ntheorem d : b := c\n", &[]), ["3\td\tmaxHeartbeats\tdefault\t9\tlower"]);
        // 0 is no limit; the depth that no `end` brings back; deleted neighbours
        assert_eq!(rows("set_option maxHeartbeats 0 in\ntheorem a : b := c\n", &[], "theorem a : b := c\n", &[("maxHeartbeats", "4000000")]), ["1\ta\tmaxHeartbeats\t0\t4000000\tlower"]);
        assert_eq!(rows("set_option maxRecDepth 9 in\ntheorem a : b := c\nset_option autoImplicit true\ntheorem d : b := c\n", &[], "set_option maxRecDepth 9 in\ntheorem a : b := c\ntheorem d : b := c\n", &[]), ["3\td\tmaxRecDepth\tdefault\t9\tlower"]);
        assert_eq!(rows("theorem x : b := c\nset_option maxHeartbeats 9 in\ntheorem a : b := c\n", &[], "set_option maxHeartbeats 9 in\ntheorem a : b := d\n", &[]), none);
        // two `open X`, the first goes with its neighbour: the other one is not taken for it
        assert_eq!(rows("open X\ntheorem x : b := c\ntheorem y : b := c\nset_option maxHeartbeats 9\nopen X\ntheorem a : b := c\n", &[], "theorem y : b := c\nset_option maxHeartbeats 9\nopen X\ntheorem a : b := c\n", &[]), none);
    }
}
