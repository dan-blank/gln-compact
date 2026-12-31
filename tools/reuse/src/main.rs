//! reuse check OLDSRC NEWSRC OLDLIB NEWLIB NOTES LIST: for each file of LIST: `same` (its old result is what a compile of the new text gives) or `compile`, and why.
//! OLDLIB, NEWLIB: folders with .olean, several with `:`, the first that has the file counts. NOTES: MODULE.asks as asked.so writes them. A file of the libraries (Mathlib) is not there and never changes.
//! reuse facts OLEAN: the facts of a compiled file.
mod facts; mod olean; use facts::*; use std::collections::{HashMap, HashSet}; use std::rc::Rc;
struct Lib { dirs: Vec<String>, mods: HashMap<String, Option<Rc<Module>>> }
impl Lib {
    fn new(s: &str) -> Lib { Lib { dirs: s.split(':').map(String::from).collect(), mods: HashMap::new() } }
    fn get(&mut self, m: &str) -> Option<Rc<Module>> {
        if let Some(x) = self.mods.get(m) { return x.clone() } let p = m.replace('.', "/") + ".olean";
        let r = self.dirs.iter().map(|d| format!("{d}/{p}")).find(|p| std::path::Path::new(p).exists()).map(|p| Rc::new(read(&p, m).unwrap_or_else(|e| panic!("{e}")))); self.mods.insert(m.into(), r.clone()); r }
    /// everything below, in Lean's order of loading: depth first, a file after its imports
    fn below(&mut self, m: &str) -> Vec<(String, Rc<Module>)> {
        fn go(l: &mut Lib, m: &str, seen: &mut HashSet<String>, a: &mut Vec<(String, Rc<Module>)>) { if !seen.insert(m.into()) { return } if let Some(x) = l.get(m) { for i in &x.imports { go(l, i, seen, a) } a.push((m.into(), x)) } }
        let mut a = vec![]; let mut s = HashSet::new(); s.insert(m.to_string()); if let Some(x) = self.get(m) { for i in &x.imports { go(self, i, &mut s, &mut a) } } a }
}
struct Asks { v: Vec<u64>, own: bool, text: String, grind: bool, words: HashMap<String, bool> }
impl Asks {
    fn has(&self, k: u64) -> bool { self.v.binary_search(&k).is_ok() }
    fn meets(&mut self, w: &When) -> bool { match w { When::Asked(k) => self.has(*k), When::Own(k, _) if self.own => self.has(*k), When::Own(_, k) => k.is_none_or(|k| self.has(k)), When::Always => true, When::Grind => self.grind, When::Text(ws) => ws.iter().any(|w| { if let Some(&b) = self.words.get(w) { return b } let b = self.text.contains(w.as_str()); self.words.insert(w.clone(), b); b }) } }
}
type Rows = HashMap<(String, u64), (u64, String)>;
fn rows(ms: &[(String, Rc<Module>)], a: &mut Asks, only: Option<&HashSet<(String, u64)>>) -> Rows {
    let mut r: Rows = HashMap::new(); let mut once = HashSet::new();
    for (_, m) in ms { for f in &m.facts { if only.is_some_and(|o| !o.contains(&(f.table.clone(), f.key))) || !a.meets(&f.when) || f.set && !once.insert((f.table.clone(), f.key, f.val)) { continue }
        let e = r.entry((f.table.clone(), f.key)).or_insert((0, f.shown.clone())); e.0 = if f.set { e.0.wrapping_add(olean::mix(f.val)) } else { olean::mix(e.0 ^ f.val).wrapping_add(f.val) } } } r }
fn check(m: &str, old: &mut Lib, new: &mut Lib, a: &mut Asks, imports: &[String]) -> Result<(), String> {
    let (x, _) = (old.below(m), 0); let mut y = vec![]; { let mut seen: HashSet<String> = HashSet::new(); seen.insert(m.into()); for i in imports { for (n, k) in new.below(i) { if seen.insert(n.clone()) { y.push((n, k)) } } if seen.insert(i.clone()) { if let Some(k) = new.get(i) { y.push((i.clone(), k)) } } } }
    let sx: HashMap<&str, u64> = x.iter().map(|(n, k)| (n.as_str(), k.sum)).collect(); let sy: HashMap<&str, u64> = y.iter().map(|(n, k)| (n.as_str(), k.sum)).collect();
    let kept = |v: &[(String, Rc<Module>)]| v.iter().filter(|(n, _)| sx.contains_key(n.as_str()) && sy.contains_key(n.as_str())).map(|(n, _)| n.clone()).collect::<Vec<_>>();
    let only = if kept(&x) == kept(&y) {   // same order: only what changed files say can matter
        let mut o = HashSet::new(); for (v, w) in [(&x, &sy), (&y, &sx)] { for (n, k) in v { if w.get(n.as_str()) != Some(&k.sum) { for f in &k.facts { if a.meets(&f.when) { o.insert((f.table.clone(), f.key)); } } } } }
        if o.is_empty() { return Ok(()) } Some(o) } else { None };
    let (p, q) = (rows(&x, a, only.as_ref()), rows(&y, a, only.as_ref())); let mut why: Vec<String> = vec![];
    for (k, v) in &p { match q.get(k) { None => why.push(format!("gone: {} {}", k.0, v.1)), Some(w) if w.0 != v.0 => why.push(format!("other: {} {}", k.0, v.1)), _ => () } }
    for (k, v) in &q { if !p.contains_key(k) { why.push(format!("new: {} {}", k.0, v.1)) } }
    why.sort(); if why.is_empty() { Ok(()) } else { Err(format!("{} answers\t{}", why.len(), why[..why.len().min(3)].join("; "))) }
}
fn main() { std::thread::Builder::new().stack_size(1 << 30).spawn(run).unwrap().join().unwrap() }
fn run() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    if a[0] == "facts" { for f in read(&a[1], "").unwrap().facts { println!("{}\t{}\t{:016x}\t{:?}", f.table, f.shown, f.val, f.when) } return }
    if a[0] == "differ" { for f in std::fs::read_to_string(&a[3]).unwrap().lines() { let g = f.replace(".lean", ".olean"); match differ(&format!("{}/{g}", a[1]), &format!("{}/{g}", a[2])) { Ok(v) => println!("{f}\t{}", v.join(" ")), Err(_) => println!("{f}\tmissing") } } return }   // reuse differ LIBA LIBB LIST: which parts are not the same; in brackets: parts no other file reads
    // reuse serve OLDLIB NEWLIB STATE: a line `check TAB file TAB old text TAB new text TAB notes` (the caller has compared the options) or `differ TAB file`; one line back for each. NEWLIB may grow meanwhile: ask only for files whose imports are ready.
    if a[0] == "serve" { let mut j = Judge { old: Lib::new(&a[1]), new: Lib::new(&a[2]), state: Some(a[3].clone()) };
        for l in std::io::stdin().lines() { let l = l.unwrap(); let c: Vec<&str> = l.split('\t').collect();
            let r = if c[0] == "differ" { let g = c[1].replace(".lean", ".olean"); differ(&format!("{}/{g}", a[1]), &format!("{}/{g}", a[2])).map_or("missing".into(), |v| v.join(" ")) } else { match j.judge(c[1], c[2], c[3], c[4], Ok(())) { Ok(()) => "same".into(), Err(e) => format!("compile\t{e}") } };
            println!("{r}"); use std::io::Write; std::io::stdout().flush().unwrap(); } return }
    // check: OPTS=equal (the caller has compared the options of all files) or a table `file TAB old TAB new`; STATE: what else the compile saw, 16 hex digits as build.py makes them. Without them nothing is `same`.
    let opts = std::env::var("OPTS").ok(); let table: HashMap<String, bool> = match opts.as_deref() { None | Some("equal") => HashMap::new(), Some(p) => std::fs::read_to_string(p).unwrap().lines().filter_map(|l| { let c: Vec<&str> = l.split('\t').collect(); (c.len() == 3).then(|| (c[0].to_string(), c[1] == c[2])) }).collect() };
    let mut j = Judge { old: Lib::new(&a[3]), new: Lib::new(&a[4]), state: std::env::var("STATE").ok() }; let (mut s, mut c) = (0, 0);
    for f in std::fs::read_to_string(&a[6]).unwrap().lines().filter(|l| !l.is_empty()) {
        let o = match opts.as_deref() { None => Err("options not given"), Some("equal") => Ok(()), _ => match table.get(f) { Some(true) => Ok(()), Some(false) => Err("other options"), None => Err("options not given") } };
        match j.judge(f, &format!("{}/{f}", a[1]), &format!("{}/{f}", a[2]), &format!("{}/{}.asks", a[5], f[..f.len() - 5].replace('/', ".")), o) { Ok(()) => { s += 1; println!("same\t{f}") } Err(e) => { c += 1; println!("compile\t{f}\t{e}") } } }
    eprintln!("same {s}, compile {c}");
}
struct Judge { old: Lib, new: Lib, state: Option<String> }
/// what reads more than text and imports: files, clock, other programs; and what reads tables the checker leaves out (`OUT`: the frequencies behind suggestions)
const OUTSIDE: [&str; 13] = ["include_str", "IO.FS", "IO.Process", "IO.getEnv", "IO.rand", "IO.mono", "IO.appPath", "suggestions", "exact?", "apply?", "rw?", "try?", "#find"];
impl Judge {
    fn judge(&mut self, f: &str, old: &str, new: &str, notes: &str, options: Result<(), &str>) -> Result<(), String> {
        let m = f[..f.len() - 5].replace('/', "."); let (Ok(t), Ok(u)) = (std::fs::read_to_string(old), std::fs::read_to_string(new)) else { return Err("no text".into()) }; if t != u { return Err("own text".to_string()) } options?;
        if let Some(w) = OUTSIDE.iter().find(|w| t.contains(**w)) { return Err(format!("reads more than its imports: {w}")) }
        let Ok(b) = std::fs::read(notes) else { return Err("no notes".into()) }; let v: Vec<u64> = b.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect();
        if b.len() % 8 != 0 || !v.is_sorted() { return Err("notes broken".into()) } if v.first() == Some(&0) { return Err("notes with a hole".into()) } if v.first() != Some(&1) { return Err("old notes: without the questions of the start".into()) }
        let Some(st) = self.state.as_ref().and_then(|s| u64::from_str_radix(s, 16).ok()) else { return Err("state not given".into()) }; let own = v.get(1) == Some(&2); let i = 1 + own as usize;   // 2: these notes have keys for the tables of their own
        if v.len() < i + 4 || (0..4).any(|k| v[i + k] != (k as u64 + 1) << 16 | st >> (16 * k) & 0xffff) { return Err("another Mathlib or other settings".into()) }
        let grind: Vec<u64> = include_str!("grind.txt").lines().filter_map(|l| l.split_whitespace().next()?.parse().ok()).map(name_key).collect(); let g = t.contains("grind") || grind.iter().any(|k| v.binary_search(k).is_ok());
        let Some(me) = self.old.get(&m) else { return Err("no old result".into()) };
        check(&m, &mut self.old, &mut self.new, &mut Asks { v, own, text: t, grind: g, words: HashMap::new() }, &me.imports)
    }
}
