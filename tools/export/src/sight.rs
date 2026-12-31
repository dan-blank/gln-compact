//! What an edit list changes for the files above that are not edited: which modules come new into their sight, and whether anything in these can change a file
//! that does not ask for it. The rule: a file was compiled before without the new modules, so all its goals consist of constants it saw before. Then only
//! this can reach it: an instance, a `simp` lemma or another entry of an extension that is active in its namespaces and whose keys are all constants it
//! saw before; a name that a word of its text now resolves to; a name that is there twice; a search over the whole environment (`exact?`).
use crate::Res;
use crate::git::Repo;
use crate::source::{self, Command, in_word};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::fmt::Write as _;
use std::path::Path;

/// One set of the edit list: its files after the edit; `None`: the file goes. `imports`: import lines that come, `without`: those that go.
#[derive(Default)]
pub struct Edit { pub id: String, pub files: BTreeMap<String, Option<String>>, pub imports: Vec<(String, String)>, pub without: Vec<(String, String)> }

/// Definitions that go from the module `from`, and the modules that are imported for what is cited in their place.
/// A goal above can hold what stands in their place, and all this unfolds to, only if it held one of them before; so its file saw `from`.
struct Swap { from: String, to: Vec<String> }

/// An entry of an extension: `scope` is a namespace or empty; without `keys` nothing is known about where it works.
#[derive(Clone)]
struct Entry { ext: String, scope: String, what: String, keys: Vec<String> }

impl Entry {
    /// A word of a new syntax: it changes how a text is read only if the text has it.
    fn token(&self) -> bool { self.ext.ends_with("parserExtension") && self.what != "?" }

    /// Lean makes these for every structure: what stood in this one's place had them too.
    fn made(&self) -> bool { ["._sizeOf_inst", ".sizeOf_spec", ".injEq"].iter().any(|e| self.what.ends_with(e)) || self.what.contains("._sizeOf_") }
}

#[derive(Default)]
struct Brings { names: Vec<String>, entries: Vec<Entry> }

/// What the reader of compiled files (`sight/Facts.lean`) says.
#[derive(Default)]
pub struct Facts { pub twins: HashMap<String, String>, of: HashMap<String, Brings>, also: Vec<(String, String)>, types: HashSet<String> }

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kind { New, Public, Gone }

struct Name { full: String, home: String, kind: Kind, set: usize }

/// What is kept of a file's text.
struct Slim { module: String, system: bool, imports: Vec<(String, bool)>, spaces: Vec<String>, hits: Vec<(u32, bool)>, same: Vec<u32>, declares: Vec<String>, search: Option<&'static str>, tokens: HashSet<String>, lines: usize, makes: Vec<(String, String)> }

const SEARCHES: [&str; 6] = ["exact?", "apply?", "rw?", "rw_search", "try?", "observe?"];

/// Lean makes these when they are asked for, in every module anew; the same one twice is allowed.
fn on_demand(name: &str) -> bool {
    let last = name.rsplit('.').next().unwrap_or("");
    matches!(last, "eq_def" | "eq_unfold" | "congr_simp" | "induct" | "induct_unfolding" | "fun_cases" | "fun_cases_unfolding") || ["eq_", "hcongr_", "match_"].iter().any(|p| last.strip_prefix(p).is_some_and(|n| n.starts_with(|c: char| c.is_ascii_digit())))
}

fn module(path: &str) -> String { path.trim_end_matches(".lean").replace('/', ".") }

pub fn facts(text: &str) -> Facts {
    let mut out = Facts::default();
    for l in text.lines() {
        let c: Vec<&str> = l.split('\t').collect();
        match c[..] {
            [m, "also", n] => out.also.push((n.into(), m.into())),
            [_, "type", n] => _ = out.types.insert(n.into()),
            [m, "name" | "alias", n] => out.of.entry(m.into()).or_default().names.push(n.into()),
            [m, "acts", ext, scope, what, ref keys @ ..] => out.of.entry(m.into()).or_default().entries.push(Entry { ext: ext.into(), scope: if scope == "-" { String::new() } else { scope.into() }, what: what.into(), keys: keys.iter().map(ToString::to_string).collect() }),
            [m, ..] => _ = out.of.entry(m.into()).or_default(),
            _ => {}
        }
    }
    out
}

/// The words of a text with their dots; `true`: something with a dot stands in front (`(x).foo`, `.foo`).
fn words(code: &str) -> impl Iterator<Item = (bool, &str)> {
    let inside = |c: char| in_word(c) || matches!(c, '.' | '«' | '»' | '₀'..='₉');
    code.split(move |c| !inside(c)).filter_map(|w| {
        let t = w.trim_start_matches('.');
        let t = t.trim_end_matches('.');
        (!t.is_empty()).then_some((w.starts_with('.'), t))
    })
}

/// All namespaces that are open somewhere in the file, and some that are not.
fn spaces(file: &source::SourceFile, wanted: &HashSet<String>) -> HashSet<String> {
    let mut around: HashSet<String> = HashSet::from([String::new()]);
    for i in &file.items {
        let names = i.names.iter().filter_map(|n| n.rsplit_once('.').map(|x| x.0));
        for s in names.chain([i.space.as_str()]) {
            let mut s = s;
            while !s.is_empty() && around.insert(s.into()) { s = s.rsplit_once('.').map_or("", |x| x.0); }
        }
    }
    let mut opened: Vec<String> = vec![];
    for (at, _) in file.code.match_indices("open") {
        if file.code[..at].ends_with(|c| in_word(c) || c == '.') { continue; }
        let rest = &file.code[at + 4..];
        if !rest.starts_with(char::is_whitespace) { continue; }
        let end = rest.match_indices('\n').find(|(i, _)| !rest[i + 1..].starts_with([' ', '\t'])).map_or(rest.len(), |x| x.0);
        for w in rest[..end].split_whitespace() {
            if matches!(w, "in" | "hiding" | "renaming") || w.starts_with('(') || !w.starts_with(|c: char| in_word(c) || c == '«') { break; }
            if w != "scoped" { opened.push(w.replace(['«', '»'], "").trim_start_matches("_root_.").into()); }
        }
    }
    for l in file.text.lines().filter(|l| l.contains("p2m_")) {
        opened.extend(l.split('"').skip(1).step_by(2).flat_map(str::split_whitespace).map(|w| w.split('~').next().unwrap_or("").to_string()));
    }
    // `open B` inside `A` opens `A.B` too, also behind `open A`; `wanted` has with a namespace all those around it
    around.retain(|s| s.is_empty() || wanted.contains(s));
    let mut all = around;
    for _ in 0..2 {
        let more: Vec<String> = all.iter().flat_map(|a| opened.iter().map(move |o| if a.is_empty() { o.clone() } else { format!("{a}.{o}") })).filter(|s| wanted.contains(s)).collect();
        all.extend(more);
    }
    all
}

/// The names looked for, by full name and by last part.
struct Wanted { full: HashMap<String, Vec<u32>>, last: HashMap<String, Vec<u32>>, spaces: HashSet<String>, unnamed: HashMap<String, Vec<(String, u32)>>, tokens: HashSet<String> }

impl Wanted {
    fn new(names: &[Name], entries: impl Iterator<Item = String>) -> Wanted {
        let mut w = Wanted { full: HashMap::new(), last: HashMap::new(), spaces: HashSet::new(), unnamed: HashMap::new(), tokens: HashSet::new() };
        for e in entries { let mut s = e.as_str(); while !s.is_empty() && w.spaces.insert(s.into()) { s = s.rsplit_once('.').map_or("", |x| x.0); } }
        for (i, n) in names.iter().enumerate() {
            w.full.entry(n.full.clone()).or_default().push(i as u32);
            w.last.entry(n.full.rsplit('.').next().unwrap_or("").into()).or_default().push(i as u32);
            let (space, last) = n.full.rsplit_once('.').unwrap_or(("", &n.full));
            if last.starts_with("inst") { w.unnamed.entry(space.into()).or_default().push((last.into(), i as u32)); }
            let mut s = n.full.as_str();
            while let Some((a, _)) = s.rsplit_once('.') { w.spaces.insert(a.into()); s = a; }
        }
        w
    }
}

fn slim(path: &str, text: String, w: &Wanted) -> Slim {
    let f = source::read(path, text);
    let system = f.items.iter().take(3).any(|i| f.code[i.start..].starts_with("module") && !f.code[i.start + 6..].starts_with(in_word)) || f.code.trim_start().starts_with("module\n");
    let imports = f.code.lines().filter_map(|l| {
        let (l, public) = l.strip_prefix("public ").map_or((l, false), |l| (l, true));
        let l = l.strip_prefix("meta ").unwrap_or(l).strip_prefix("import ")?.trim();
        Some((l.strip_prefix("all ").unwrap_or(l).to_string(), public || !system))
    }).collect();
    let (mut hits, mut search, mut declares) = (HashSet::new(), None, vec![]);
    let open: Vec<String> = if w.full.is_empty() && w.spaces.is_empty() { vec![] } else { spaces(&f, &w.spaces).into_iter().collect() };
    let seen: HashSet<(bool, &str)> = words(&f.code).collect();
    for (dot, word) in seen {
        search = search.or(f.code.lines().any(|l| l.trim() == "hint").then_some("hint")).or(SEARCHES.iter().find(|s| **s == word).copied());
        let word = word.trim_start_matches("_root_.");
        let plain;
        let word = if word.contains('«') { plain = word.replace(['«', '»'], ""); plain.as_str() } else { word };
        let ends = word.match_indices('.').map(|x| x.0).chain([word.len()]);
        let mut from = 0;
        for end in ends {
            let part = &word[from..end];
            if let Some(list) = w.last.get(part) {
                if !dot {
                    for s in &open {
                        let full = if s.is_empty() { word[..end].to_string() } else { format!("{s}.{}", &word[..end]) };
                        hits.extend(w.full.get(&full).into_iter().flatten().map(|&n| (n, false)));
                    }
                }
                if dot || from > 0 { hits.extend(list.iter().map(|&n| (n, true))); }
            }
            from = end + 1;
        }
    }
    let mut same: Vec<u32> = vec![];
    for i in &f.items {
        if !i.private {
            for n in &i.names { if let Some(l) = w.full.get(n) { same.extend(l); } }
            if !matches!(i.command, Command::Context | Command::Theorem | Command::Example) { declares.extend(i.names.iter().filter(|n| w.spaces.contains(*n)).cloned()); }
        }
        // an instance without a name gets one from its class: `instClass...`
        let text = &f.code[i.start..i.end];
        let head = if i.command == Command::Instance && i.names.is_empty() { text } else { text.rsplit_once("deriving").map_or("", |x| x.1) };
        if !head.is_empty() {
            for (_, c) in words(head) {
                let start = format!("inst{}", c.rsplit('.').next().unwrap_or(""));
if start.len() > 4 { same.extend(w.unnamed.get(&i.space).into_iter().flatten().filter(|x| x.0.starts_with(&start)).map(|x| x.1)); }
            }
        }
    }
    same.sort_unstable();
    same.dedup();
    let gives = makes(&f);
    let lines = f.text.lines().filter(|l| !l.trim().is_empty() && !l.trim_start().starts_with("--")).count();
    Slim { module: f.module, system, imports, spaces: open, hits: hits.into_iter().collect(), same, declares, search, tokens: w.tokens.iter().filter(|t| f.code.contains(t.as_str())).cloned().collect(), lines, makes: gives }
}

/// The instances a file gives to all above it: class and head of its last argument (empty: a variable, which meets everything).
fn makes(f: &source::SourceFile) -> Vec<(String, String)> {
    f.items.iter().filter(|i| i.command == Command::Instance).filter_map(|i| {
        let t = &f.code[i.start..i.end];
        if t[..t.find("instance")?].split_whitespace().any(|w| w == "local" || w == "scoped") { return None; }
        let t = t[..t.find(":=").or_else(|| t.find(" where")).unwrap_or(t.len())].split("\n  |").next()?;
        let (mut depth, mut at) = (0, None);
        for (j, c) in t.char_indices() { match c { '(' | '[' | '{' | '⦃' => depth += 1, ')' | ']' | '}' | '⦄' => depth -= 1, ':' if depth == 0 => at = Some(j + 1), _ => {} } }
        let head = |w: &str| w.trim_start_matches(['(', '@']).trim_end_matches(')').rsplit('.').next().unwrap_or("").to_string();
        let mut rest = t[at?..].split_whitespace();
        let class = head(rest.next()?);
        let rest = rest.collect::<Vec<_>>().join(" ");
        let last = if rest.ends_with(')') { rest.rfind('(').map_or("", |j| &rest[j..]) } else { &rest };
        let of = if rest.ends_with(')') { last.split(' ').next() } else { last.split(' ').next_back() }.map(head).unwrap_or_default();
        Some((class, if of.chars().count() <= 2 { String::new() } else { of }))
    }).collect()
}

/// The place of every module in the order in which Lean loads them for this file: imports in the order of the text, what they need first
/// (`importModulesCore`). Instances and `simp` lemmas are entered in this order, and of two of equal priority the last one is tried first.
fn load(imports: &[Vec<(u32, bool)>], of: u32) -> HashMap<u32, u32> {
    let (mut place, mut seen, mut stack) = (HashMap::new(), HashSet::from([of]), vec![(of, 0)]);
    while let Some((f, k)) = stack.pop() {
        if let Some(x) = imports[f as usize].get(k) { stack.push((f, k + 1)); if seen.insert(x.0) { stack.push((x.0, 0)); } } else { let n = place.len() as u32; place.insert(f, n); }
    }
    place
}

/// Two modules that this file saw before, with an instance each that can meet the same goal, whose order is another one now.
fn turned(files: &[Slim], a: &HashMap<u32, u32>, b: &HashMap<u32, u32>) -> (bool, Option<String>) {
    let mut both: Vec<(u32, u32, u32)> = a.iter().filter(|x| !files[*x.0 as usize].makes.is_empty()).filter_map(|(f, x)| Some((*x, *b.get(f)?, *f))).collect();
    both.sort_unstable();
    if both.windows(2).all(|w| w[0].1 < w[1].1) { return (false, None); }
    let mut classes: HashMap<&str, Vec<(u32, u32, &str)>> = HashMap::new();
    for &(_, y, f) in &both { for (c, of) in &files[f as usize].makes { classes.entry(c).or_default().push((y, f, of)); } }
    let mut all: Vec<_> = classes.into_iter().collect();
    all.sort_unstable();
    for (c, l) in all { for (j, x) in l.iter().enumerate() { for y in &l[j + 1..] { if x.0 > y.0 && (x.2 == y.2 || x.2.is_empty() || y.2.is_empty()) { return (true, Some(format!("order {c} {} {}", files[x.1 as usize].module, files[y.1 as usize].module))); } } } }
    (true, None)
}

/// What these files see, themselves included.
fn cone(imports: &[Vec<(u32, bool)>], from: impl IntoIterator<Item = u32>) -> HashSet<u32> {
    let mut todo: Vec<u32> = from.into_iter().collect();
    let mut out: HashSet<u32> = todo.iter().copied().collect();
    while let Some(i) = todo.pop() { for x in &imports[i as usize] { if out.insert(x.0) { todo.push(x.0); } } }
    out
}

/// Sets of bits, one row per file.
struct Bits { words: usize, rows: Vec<u64> }
impl Bits {
    fn new(rows: usize, bits: usize) -> Bits { let words = bits.div_ceil(64).max(1); Bits { words, rows: vec![0; rows * words] } }
    fn row(&self, i: usize) -> &[u64] { &self.rows[i * self.words..(i + 1) * self.words] }
    fn has(&self, i: usize, b: usize) -> bool { self.row(i)[b / 64] >> (b % 64) & 1 == 1 }
}

pub struct Graph { files: Vec<Slim>, number: HashMap<String, u32>, imports: Vec<Vec<(u32, bool)>> }

impl Graph {
    fn new(files: Vec<Slim>) -> Graph {
        let number: HashMap<String, u32> = files.iter().enumerate().map(|(i, f)| (f.module.clone(), i as u32)).collect();
        let imports = files.iter().map(|f| f.imports.iter().filter_map(|(m, p)| Some((*number.get(m)?, *p))).collect()).collect();
        Graph { files, number, imports }
    }

    fn order(&self, imports: &[Vec<(u32, bool)>]) -> Res<Vec<u32>> {
        let mut left: Vec<usize> = imports.iter().map(Vec::len).collect();
        let mut above = vec![vec![]; imports.len()];
        for (i, d) in imports.iter().enumerate() { for x in d { above[x.0 as usize].push(i as u32); } }
        let mut todo: VecDeque<u32> = (0..imports.len() as u32).filter(|&i| left[i as usize] == 0).collect();
        let mut out = vec![];
        while let Some(i) = todo.pop_front() {
            out.push(i);
            for &y in &above[i as usize] { left[y as usize] -= 1; if left[y as usize] == 0 { todo.push_back(y); } }
        }
        if out.len() < imports.len() { return Err("a circle of imports".into()); }
        Ok(out)
    }

    /// For every file which of `these` it sees. A file outside the module system sees everything below it; one inside only what is passed on in public.
    fn sees(&self, imports: &[Vec<(u32, bool)>], these: &[u32]) -> Res<Bits> {
        let (mut all, mut passed) = (Bits::new(imports.len(), these.len()), Bits::new(imports.len(), these.len()));
        let bit: HashMap<u32, usize> = these.iter().enumerate().map(|(b, f)| (*f, b)).collect();
        let k = all.words;
        for i in self.order(imports)? {
            let i = i as usize;
            let (mut a, mut p) = (vec![0u64; k], vec![0u64; k]);
            for &(x, public) in &imports[i] {
                let from = if self.files[i].system { &passed } else { &all };
                for (j, v) in from.row(x as usize).iter().enumerate() { a[j] |= v; if public { p[j] |= passed.row(x as usize)[j]; } }
                if let Some(b) = bit.get(&x) { a[b / 64] |= 1 << (b % 64); if public { p[b / 64] |= 1 << (b % 64); } }
            }
            all.rows[i * k..(i + 1) * k].copy_from_slice(&a);
            passed.rows[i * k..(i + 1) * k].copy_from_slice(&p);
        }
        Ok(all)
    }
}

/// Per file above: `None` if it sees nothing new and no name of it changes its meaning, else why it can change (empty: it cannot).
pub struct Verdict { pub id: String, pub edited: usize, pub above: usize, pub new: BTreeSet<String>, pub sees: usize, pub changed: BTreeMap<String, Vec<String>>, pub takes: Vec<String>, pub hours: f64, pub order: (usize, BTreeMap<String, String>), pub homeless: usize }

pub struct Judge { graph: Graph, names: Vec<Name>, facts: Facts, edits: Vec<Edit>, takes: Vec<Vec<(String, (String, String))>>, swaps: Vec<Vec<Swap>>, moved: HashSet<String>, homes: HashSet<String> }

/// What a file does to the files above without being named there, and the namespace it is limited to (or empty).
fn acts(f: &source::SourceFile) -> BTreeSet<(String, String)> {
    let quiet = |a: &str| matches!(a.trim(), "" | "inherit_doc" | "nolint" | "deprecated" | "reducible" | "irreducible" | "inline" | "implicit_reducible" | "instance_reducible" | "expose" | "defeq") || a.trim().starts_with("nolint") || a.trim().starts_with("deprecated");
    f.items.iter().filter_map(|i| {
        let t = &f.code[i.start..i.end];
        let does = matches!(i.command, Command::Instance | Command::Meta) || i.attributes.iter().flat_map(|a| a.split(',')).any(|a| !quiet(a) && !a.trim().starts_with("local")) || t.starts_with("attribute") || t.contains("\nderiving") || t.contains(" deriving ");
        let mut w = t.split_whitespace();
        // what is local ends with its file
        let local = t[..t.find("instance").unwrap_or(0)].split_whitespace().any(|w| w == "local") || t.starts_with("local") || t.starts_with("attribute [local") || t.starts_with("attribute [-");
        let scoped = i.attributes.iter().flat_map(|a| a.split(',')).any(|a| a.trim().starts_with("scoped")) || t[..t.find("instance").unwrap_or(0)].split_whitespace().any(|w| w == "scoped") || t.starts_with("scoped") || t.starts_with("attribute [scoped");
        let name = if i.names.is_empty() { format!("{} {}", w.next().unwrap_or(""), w.next().unwrap_or("")) } else { i.names.join(" ") };
        (does && !local).then(|| (name, if scoped { i.space.clone() } else { String::new() }))
    }).collect()
}

fn public(f: &source::SourceFile) -> BTreeSet<String> {
    f.items.iter().filter(|i| !i.private && !matches!(i.command, Command::Context | Command::Example)).flat_map(|i| i.names.clone()).collect()
}

impl Judge {
    /// `before`: the edited files as they are now. `read`: calls the function for every file of the repository.
    pub fn new(edits: Vec<Edit>, facts: Facts, library: &str, before: &HashMap<String, String>, read: impl FnOnce(&(dyn Fn(&str, String) -> SlimFile + Sync)) -> Res<Vec<SlimFile>>) -> Res<Judge> {
        let mut names: Vec<Name> = vec![];
        for (m, b) in &facts.of { for n in b.names.iter().filter(|n| !on_demand(n)) { names.push(Name { full: n.clone(), home: m.clone(), kind: Kind::New, set: usize::MAX }); } }
        let acting: HashSet<&str> = facts.of.values().flat_map(|b| &b.entries).filter(|e| e.scope.is_empty()).map(|e| e.what.as_str()).collect();
        let homes: HashMap<&str, &str> = facts.of.iter().flat_map(|(m, b)| b.names.iter().map(move |n| (n.as_str(), m.as_str()))).collect();
        let (mut takes, mut swaps) = (vec![], vec![]);
        let mut moved = HashSet::new();
        for (k, e) in edits.iter().enumerate() {
            let (mut gone, mut from, mut known) = (vec![], vec![], vec![]);
            for (path, after) in &e.files {
                let old = source::read(path, before.get(path).ok_or_else(|| format!("{path}: not in the repository"))?.clone()); // a new file: empty
                let new = source::read(path, after.clone().unwrap_or_default());
                gone.extend(acts(&old).difference(&acts(&new)).map(|n| (old.module.clone(), n.clone())));
                let (a, b) = (public(&old), public(&new));
                let defs = |f: &source::SourceFile| f.items.iter().filter(|i| matches!(i.command, Command::Instance | Command::Other(_))).flat_map(|i| i.names.clone()).collect::<HashSet<_>>();
                for d in defs(&old).difference(&defs(&new)) {
                    match facts.twins.get(d).and_then(|b| homes.get(b.as_str())) { Some(h) => known.push(Swap { from: old.module.clone(), to: vec![(*h).to_string()] }), None => from.push(old.module.clone()) }
                }
                names.extend(b.difference(&a).map(|n| Name { full: n.clone(), home: old.module.clone(), kind: Kind::Public, set: k }));
                names.extend(a.difference(&b).map(|n| Name { full: n.clone(), home: old.module.clone(), kind: Kind::Gone, set: k }));
            }
            // what stands in their place acts as they did
            moved.extend(gone.iter().flat_map(|(_, (n, _))| n.split(' ')).filter_map(|n| facts.twins.get(n).cloned()));
            // merged with one that acts too: the same term comes from the other one
            gone.retain(|(_, (n, _))| !n.split(' ').all(|n| facts.twins.get(n).is_some_and(|b| acting.contains(b.as_str()))));
            takes.push(gone);
            // where a definition's successor is, the list of merges says; without it: anywhere in the new imports of the set
            from.sort(); from.dedup();
            let to: Vec<String> = e.imports.iter().map(|i| i.1.clone()).collect();
            swaps.push(from.into_iter().map(|from| Swap { from, to: to.clone() }).chain(known).collect());
        }
        let mut wanted = Wanted::new(&names, facts.of.values().flat_map(|b| b.entries.iter().map(|e| e.scope.clone())));
        wanted.spaces.extend(takes.iter().flatten().map(|t: &(String, (String, String))| t.1.1.clone()).filter(|s| !s.is_empty()));
        wanted.tokens = facts.of.values().flat_map(|b| &b.entries).filter(|e| e.token()).map(|e| e.what.clone()).collect();
        let mut files: Vec<Slim> = read(&|path, text| SlimFile(slim(path, text, &wanted)))?.into_iter().map(|f| f.0).collect();
        for l in library.lines() {
            let mut c = l.split('\t');
            let Some(m) = c.next() else { continue };
            files.push(Slim { module: m.into(), system: false, imports: c.map(|x| (x.to_string(), true)).collect(), spaces: vec![], hits: vec![], same: vec![], declares: vec![], search: None, tokens: HashSet::new(), lines: 0, makes: vec![] });
        }
        let number: HashMap<&str, usize> = files.iter().enumerate().map(|(i, f)| (f.module.as_str(), i)).collect();
        let more: Vec<(usize, u32)> = facts.also.iter().filter_map(|(n, m)| Some((*number.get(m.as_str())?, wanted.full.get(n)?))).flat_map(|(f, l)| l.iter().map(move |&n| (f, n))).collect();
        for (f, n) in more { files[f].same.push(n); }
        let homes = facts.of.values().flat_map(|b| b.names.iter().cloned()).collect();
        Ok(Judge { homes, graph: Graph::new(files), names, facts, edits, takes, swaps, moved })
    }

    /// `which`: the sets taken together.
    pub fn judge(&self, id: &str, which: &[usize]) -> Res<Verdict> {
        let g = &self.graph;
        let at = |m: &str| g.number.get(m).copied().ok_or_else(|| format!("{m}: no such module"));
        let (mut imports, mut edited, mut universe) = (g.imports.clone(), HashSet::new(), HashSet::new());
        let mut cones: HashMap<u32, HashSet<u32>> = HashMap::new();
        // an import of what the file saw before brings nothing, neither to it nor to the files above
        let mut below = |f: u32| -> HashSet<u32> { cones.entry(f).or_insert_with(|| if g.files[f as usize].system { HashSet::new() } else { cone(&g.imports, [f]) }).clone() };
        for &k in which {
            for (file, m) in &self.edits[k].without { let (f, m) = (at(&module(file))?, at(m)?); imports[f as usize].retain(|x| x.0 != m); }
        }
        for &k in which {
            for (file, m) in &self.edits[k].imports {
                let (f, m) = (at(&module(file))?, at(m)?);
                imports[f as usize].push((m, true));
                if !below(f).contains(&m) { universe.insert(m); }
            }
            for (file, after) in &self.edits[k].files {
                let f = at(&module(file))?;
                edited.insert(f);
                if after.is_none() { imports[f as usize].clear(); }
            }
        }
        for &k in which { for (file, after) in &self.edits[k].files { if after.is_none() { let f = at(&module(file))?; for d in &mut imports { d.retain(|x| x.0 != f); } } } }
        universe = cone(&imports, universe);
        let mut these: Vec<u32> = universe.iter().copied().collect();
        these.sort_unstable();
        let news = these.len();
        // files that also declare a name of these, homes of names that changed, and the edited files themselves
        let ours = |n: &Name| n.kind == Kind::New && g.number.get(&n.home).is_some_and(|h| universe.contains(h)) || n.set != usize::MAX && which.contains(&n.set);
        let mut twice: HashMap<&str, BTreeSet<u32>> = HashMap::new();
        for (i, f) in g.files.iter().enumerate() {
            for &n in &f.same { if ours(&self.names[n as usize]) && self.names[n as usize].kind != Kind::Gone { twice.entry(&self.names[n as usize].full).or_default().insert(i as u32); } }
        }
        for n in self.names.iter().filter(|n| ours(n) && n.kind != Kind::Gone) { twice.entry(&n.full).or_default().insert(at(&n.home)?); }
        let gone: HashSet<(&str, u32)> = self.names.iter().filter(|n| n.kind == Kind::Gone && which.contains(&n.set)).filter_map(|n| Some((n.full.as_str(), *g.number.get(&n.home)?))).collect();
        twice.retain(|n, l| { l.retain(|f| !gone.contains(&(*n, *f))); l.len() > 1 });
        let mut place: HashMap<u32, usize> = these.iter().enumerate().map(|(b, f)| (*f, b)).collect();
        for f in twice.values().flatten().copied().chain(edited.iter().copied()) { place.entry(f).or_insert_with(|| { these.push(f); these.len() - 1 }); }
        let parents: HashSet<&str> = self.names.iter().filter(|n| ours(n)).filter_map(|n| n.full.rsplit_once('.').map(|x| x.0)).collect();
        let mut types: HashMap<&str, Vec<u32>> = HashMap::new();
        for (i, f) in g.files.iter().enumerate() { for d in f.declares.iter().filter(|d| parents.contains(d.as_str())) { types.entry(d).or_default().push(i as u32); } }
        let swaps: Vec<(u32, HashSet<u32>)> = which.iter().flat_map(|&k| &self.swaps[k]).map(|s| Ok((at(&s.from)?, cone(&imports, s.to.iter().map(|m| at(m)).collect::<Result<Vec<_>, String>>()?)))).collect::<Res<_>>()?;
        for f in types.values().flatten().copied() { place.entry(f).or_insert_with(|| { these.push(f); these.len() - 1 }); }
        let (before, after) = (g.sees(&g.imports, &these)?, g.sees(&imports, &these)?);
        let mut home: HashMap<&str, Vec<u32>> = HashMap::new();
        for n in self.names.iter().filter(|n| n.kind == Kind::New) { if let Some(&h) = g.number.get(&n.home) { home.entry(&n.full).or_default().push(h); } }
        let mut v = Verdict { id: id.into(), edited: edited.len(), above: 0, new: BTreeSet::new(), sees: 0, changed: BTreeMap::new(), takes: which.iter().flat_map(|&k| self.takes[k].iter().map(|t| t.1.0.clone())).collect(), hours: 0.0, order: Default::default(), homeless: self.facts.twins.values().filter(|b| !self.facts.of.is_empty() && !self.homes.contains(*b)).count() };
        for (i, f) in g.files.iter().enumerate() {
            if edited.contains(&(i as u32)) || !edited.iter().any(|e| after.has(i, place[e]) || before.has(i, place[e])) { continue; }
            v.above += 1;
            let fresh: Vec<usize> = (0..news).filter(|&b| after.has(i, b) && !before.has(i, b)).collect();
            let new: HashSet<u32> = fresh.iter().map(|&b| these[b]).collect();
            v.sees += usize::from(!new.is_empty());
            let mut why = BTreeSet::new();
            // a definition that went is cited from elsewhere now: goals above can hold the other one, though this file does not name it
            let swapped: Vec<&HashSet<u32>> = swaps.iter().filter(|s| before.has(i, place[&s.0])).map(|s| &s.1).collect();
            let unknown = |h: &u32| new.contains(h) && !swapped.iter().any(|s| s.contains(h));
            for &m in &new {
                let m = &g.files[m as usize].module;
                v.new.insert(m.clone());
                let Some(b) = self.facts.of.get(m) else { why.insert(format!("no facts {m}")); continue };
                for e in &b.entries {
                    let asleep = !e.scope.is_empty() && !f.spaces.contains(&e.scope);
                    let strange = e.keys.iter().any(|k| home.get(k.as_str()).is_some_and(|l| l.iter().all(|h| if e.made() || self.moved.contains(&e.what) { new.contains(h) } else { unknown(h) })));
                    if e.token() && !f.tokens.contains(&e.what) { continue; }
                    if !asleep && !strange { why.insert(format!("acts {} {} ({m})", e.ext.rsplit('.').next().unwrap_or(""), e.what)); }
                }
            }
            for &(n, dot) in &f.hits {
                let n = &self.names[n as usize];
                if !ours(n) { continue; }
                let Some(&h) = g.number.get(&n.home) else { continue };
                let reach = match n.kind { Kind::New => new.contains(&h), Kind::Public => after.has(i, place[&h]), Kind::Gone => before.has(i, place[&h]) };
                let parent = n.full.rsplit_once('.').map_or("", |x| x.0);
                // `x.foo` for a type that is new itself: no term of the file has that type
                let typed = parent == "Function" || self.facts.types.contains(parent) || types.get(parent).is_some_and(|l| l.iter().any(|h| *h == i as u32 || after.has(i, place[h]) && !unknown(h)));
                if reach && (!dot || typed) { why.insert(format!("{}{} {}", match n.kind { Kind::New => "name", Kind::Public => "public", Kind::Gone => "gone" }, if dot { " behind a dot" } else { "" }, n.full)); }
            }
            for (n, l) in &twice {
                let count = |b: &Bits| l.iter().filter(|x| **x == i as u32 || b.has(i, place[x])).count();
                if count(&after) > 1 && count(&after) > count(&before) { why.insert(format!("twice {n}")); }
            }
            for (m, (n, scope)) in which.iter().flat_map(|&k| &self.takes[k]) { if (scope.is_empty() || f.spaces.contains(scope)) && before.has(i, place[&at(m)?]) { why.insert(format!("takes {n}")); } }
            if let (Some(s), false) = (f.search, new.is_empty()) { why.insert(format!("search {s}")); }
            if !why.is_empty() { v.hours += (3.0 + 0.028 * f.lines as f64) / 3600.0; v.changed.insert(f.module.clone(), why.into_iter().collect()); }
        }
        // the imports as they stand in the new texts
        for &k in which {
            for (path, after) in &self.edits[k].files {
                let (Some(t), f) = (after, at(&module(path))?) else { continue };
                let place: HashMap<String, usize> = t.lines().filter_map(|l| imports_of(l)).enumerate().map(|(i, m)| (m, i)).collect();
                imports[f as usize].sort_by_key(|x| place.get(&g.files[x.0 as usize].module).copied().unwrap_or(usize::MAX));
            }
        }
        let same: HashSet<u32> = edited.iter().copied().filter(|&f| imports[f as usize].iter().map(|x| x.0).ne(g.imports[f as usize].iter().map(|x| x.0))).collect();
        if !same.is_empty() {
            let todo: Vec<u32> = (0..g.files.len() as u32).filter(|&i| !edited.contains(&i) && same.iter().any(|e| after.has(i as usize, place[e]) || before.has(i as usize, place[e]))).collect();
            let parts: Vec<Vec<(u32, (bool, Option<String>))>> = std::thread::scope(|s| {
                let all: Vec<_> = todo.chunks(todo.len().div_ceil(crate::compare::THREADS).max(1)).map(|c| { let i = &imports; s.spawn(move || c.iter().map(|&f| (f, turned(&g.files, &load(&g.imports, f), &load(i, f)))).collect()) }).collect();
                all.into_iter().map(|h| h.join().unwrap()).collect()
            });
            for (f, (any, two)) in parts.into_iter().flatten() { v.order.0 += usize::from(any); if let Some(w) = two { v.order.1.insert(g.files[f as usize].module.clone(), w); } }
        }
        Ok(v)
    }
}

/// A file's part of the graph, opaque to the caller.
pub struct SlimFile(Slim);

pub fn edits(list: &Value, text: &HashMap<String, String>) -> Res<Vec<Edit>> {
    let mut out = vec![];
    for (k, s) in list.as_array().ok_or("the edit list is no list")?.iter().enumerate() {
        let rows = |key: &str| s[key].as_array().cloned().unwrap_or_default();
        let word = |v: &Value| v.as_str().unwrap_or("").to_string();
        let mut changes: BTreeMap<String, Vec<(usize, usize, String)>> = BTreeMap::new();
        for p in rows("places") { changes.entry(word(&p["file"])).or_default().push((p["start"].as_u64().ok_or("start")? as usize, p["end"].as_u64().ok_or("end")? as usize, word(&p["put"]))); }
        for p in rows("opens") { let at = p["at"].as_u64().ok_or("at")? as usize; changes.entry(word(&p["file"])).or_default().push((at, at, word(&p["line"]))); }
        let imports: Vec<(String, String)> = rows("imports").iter().map(|r| (word(&r[0]), word(&r[1]))).collect();
        for (f, _) in &imports { changes.entry(f.clone()).or_default(); }
        let mut files = BTreeMap::new();
        for (f, mut c) in changes {
            let mut t = text.get(&f).ok_or_else(|| format!("{f}: not read"))?.clone();
            c.sort();
            for (a, b, put) in c.into_iter().rev() { if t.get(a..b).is_none() { return Err(format!("{f}: {a}..{b} is no place in it").into()); } t.replace_range(a..b, &put); }
            files.insert(f, Some(t));
        }
        for f in rows("goes") { files.insert(word(&f), None); }
        let imports = imports.into_iter().filter(|(f, _)| files.get(f).is_some_and(Option::is_some)).collect();
        out.push(Edit { id: s["id"].as_str().map_or_else(|| format!("set {k}"), str::to_string), files, imports, without: vec![] });
    }
    Ok(out)
}

fn imports_of(l: &str) -> Option<String> { let l = l.strip_prefix("public ").unwrap_or(l); let l = l.strip_prefix("meta ").unwrap_or(l).strip_prefix("import ")?.trim(); Some(l.strip_prefix("all ").unwrap_or(l).to_string()) }

fn imports(text: &str) -> BTreeSet<String> {
    text.lines().filter_map(|l| { let l = l.strip_prefix("public ").unwrap_or(l); let l = l.strip_prefix("meta ").unwrap_or(l).strip_prefix("import ")?.trim(); Some(l.strip_prefix("all ").unwrap_or(l).to_string()) }).collect()
}

/// A commit or a finished plan as one edit: the changed files with their texts before (empty: new) and after.
pub fn whole(id: &str, files: Vec<(String, String, Option<String>)>) -> (Edit, HashMap<String, String>) {
    let (mut e, mut text) = (Edit { id: id.into(), ..Edit::default() }, HashMap::new());
    for (path, old, new) in files {
        let (a, b) = (imports(&old), new.as_deref().map(imports).unwrap_or_default());
        e.imports.extend(b.difference(&a).map(|m| (path.clone(), m.clone())));
        if new.is_some() { e.without.extend(a.difference(&b).map(|m| (path.clone(), m.clone()))); }
        text.insert(path.clone(), old);
        e.files.insert(path, new);
    }
    (e, text)
}

/// `list`: `=REV` or a folder with the new texts of a finished plan (an empty one: the file goes).
fn changed(repo: &Repo, all: &[crate::git::File], list: &str) -> Res<Vec<(String, String, Option<String>)>> {
    let old: HashMap<&str, &crate::git::File> = all.iter().map(|f| (f.0.as_str(), f)).collect();
    let mut new: HashMap<String, Option<String>> = HashMap::new();
    if let Some(r) = list.strip_prefix('=') {
        let then = repo.files(r)?;
        let differ: Vec<_> = then.iter().filter(|f| old.get(f.0.as_str()).is_none_or(|o| o.1 != f.1)).cloned().collect();
        new.extend(repo.read(&differ, 2, |p, t| (p.to_string(), Some(t)))?);
        let there: HashSet<&str> = then.iter().map(|f| f.0.as_str()).collect();
        new.extend(old.keys().filter(|p| !there.contains(*p)).map(|p| ((*p).to_string(), None)));
    } else {
        let mut todo = vec![std::path::PathBuf::from(list)];
        while let Some(d) = todo.pop() {
            for x in std::fs::read_dir(d)? {
                let p = x?.path();
                if p.is_dir() { todo.push(p); } else if p.extension().is_some_and(|e| e == "lean") { let t = std::fs::read_to_string(&p)?; new.insert(p.strip_prefix(list)?.to_string_lossy().into(), (!t.is_empty()).then_some(t)); }
            }
        }
    }
    let before: Vec<_> = new.keys().filter_map(|p| old.get(p.as_str())).map(|f| (*f).clone()).collect();
    let mut text: HashMap<String, String> = repo.read(&before, 2, |p, t| (p.to_string(), t))?.into_iter().collect();
    Ok(new.into_iter().map(|(p, n)| { let o = text.remove(&p).unwrap_or_default(); (p, o, n) }).filter(|f| f.2.as_ref() != Some(&f.1)).collect())
}

pub fn sight(repo: &str, revision: &str, list: &str, library: &str, facts_file: Option<&str>, out: &str, chosen: &[&str]) -> Res {
    let (pairs, chosen): (Vec<&str>, Vec<&str>) = chosen.iter().partition(|c| c.starts_with("--merged="));
    let pairs = pairs.first().and_then(|p| p.strip_prefix("--merged="));
    let out = Path::new(out);
    std::fs::create_dir_all(out)?;
    let repo = Repo { dir: repo.into() };
    let mut all = repo.files(revision)?;
    let (edits, text) = if list.starts_with('=') || Path::new(list).is_dir() {
        let (e, text) = whole(list, changed(&repo, &all, list)?);
        (vec![e], text)
    } else {
        let list: Value = serde_json::from_str(&std::fs::read_to_string(list)?)?;
        let mut named: HashSet<&str> = HashSet::new();
        for s in list.as_array().into_iter().flatten() {
            for k in ["places", "opens"] { named.extend(s[k].as_array().into_iter().flatten().filter_map(|p| p["file"].as_str())); }
            named.extend(s["goes"].as_array().into_iter().flatten().filter_map(Value::as_str));
            named.extend(s["imports"].as_array().into_iter().flatten().filter_map(|p| p[0].as_str()));
        }
        let some: Vec<_> = all.iter().filter(|f| named.contains(f.0.as_str())).cloned().collect();
        let text: HashMap<String, String> = repo.read(&some, 2, |p, t| (p.to_string(), t))?.into_iter().collect();
        let mut edits = edits(&list, &text)?;
        if !chosen.is_empty() { edits.retain(|e| chosen.contains(&e.id.as_str()) || chosen.contains(&e.id.trim_start_matches("set "))); }
        (edits, text)
    };
    // a file that comes with the edits is read as it will be; nothing sees it before
    let known_paths: HashSet<&str> = all.iter().map(|f| f.0.as_str()).collect();
    let fresh: Vec<(String, String)> = edits.iter().flat_map(|e| &e.files).filter(|f| !known_paths.contains(f.0.as_str())).filter_map(|f| Some((f.0.clone(), f.1.clone()?))).collect();
    all.sort();
    let mut known = match facts_file { Some(f) => facts(&std::fs::read_to_string(f)?), None => Facts::default() };
    if let Some(p) = pairs { known.twins = std::fs::read_to_string(p)?.lines().filter_map(|l| l.split_once('\t')).map(|(a, b)| (a.into(), b.into())).collect(); }
    let judge = Judge::new(edits, known, &std::fs::read_to_string(library)?, &text, |work| {
        let mut files = repo.read(&all, crate::compare::THREADS, work)?;
        files.extend(fresh.iter().map(|(p, t)| { let mut f = work(p, t.clone()); f.0.imports.clear(); f }));
        Ok(files)
    })?;
    let mut rows: Vec<Verdict> = (0..judge.edits.len()).map(|k| judge.judge(&judge.edits[k].id, &[k])).collect::<Res<_>>()?;
    if judge.edits.len() > 1 { rows.push(judge.judge("all together", &(0..judge.edits.len()).collect::<Vec<_>>())?); }
    let (mut table, mut above, mut new) = ("set\tclass\tedited\tabove\tsee new modules\tnew modules\tcan change\thours\ttakes\twhy\n".to_string(), "set\tfile\twhy it can change\n".to_string(), BTreeSet::new());
    for v in &rows {
        let class = if !v.changed.is_empty() { "c" } else if v.sees == 0 { "a" } else { "b" };
        let mut tally: BTreeMap<String, usize> = BTreeMap::new();
        for w in v.changed.values() { for x in w.iter().map(|x| x.split(' ').next().unwrap_or("").to_string()).collect::<BTreeSet<_>>() { *tally.entry(x).or_default() += 1; } }
        let why = tally.iter().map(|(k, n)| format!("{k} {n}")).collect::<Vec<_>>().join(", ");
        writeln!(table, "{}\t{class}\t{}\t{}\t{}\t{}\t{}\t{:.2}\t{}\t{why}", v.id, v.edited, v.above, v.sees, v.new.len(), v.changed.len(), v.hours, v.takes.join(" "))?;
        for (f, w) in &v.changed { writeln!(above, "{}\t{}.lean\t{}", v.id, f.replace('.', "/"), w.join("; "))?; }
        new.extend(v.new.iter().cloned());
    }
    std::fs::write(out.join("sets.tsv"), table)?;
    std::fs::write(out.join("above.tsv"), above)?;
    std::fs::write(out.join("order.tsv"), rows.iter().flat_map(|v| v.order.1.iter().map(|(f, w)| format!("{}\t{}.lean\t{w}\n", v.id, f.replace('.', "/")))).collect::<String>())?;
    std::fs::write(out.join("new.txt"), new.iter().map(|m| format!("{m}\n")).collect::<String>())?;
    let last = rows.last().ok_or("no sets")?;
    println!("{} sets together: {} files above, {} see {} new modules, {} can change ({:.2} processor hours alone); {} modules without facts; order of instances: other in {} files, two that can meet one goal changed places in {}; {} successors without a known home", judge.edits.len(), last.above, last.sees, last.new.len(), last.changed.len(), last.hours, new.iter().filter(|m| !judge.facts.of.contains_key(*m)).count(), last.order.0, last.order.1.len(), last.homeless);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// U.lean is edited so that it imports B; F.lean stands above U. `brings`: the facts of B; `f`: the text of F below its import.
    fn why(old: &str, new: &str, brings: &str, f: &str) -> Vec<String> {
        let texts = [("B.lean", "theorem N.t : A := b\n".to_string()), ("U.lean", old.to_string()), ("F.lean", format!("import U\n{f}"))];
        let before = texts.iter().map(|t| (t.0.to_string(), t.1.clone())).collect();
        let edit = Edit { id: "s".into(), files: BTreeMap::from([("U.lean".into(), Some(new.to_string()))]), imports: vec![("U.lean".into(), "B".into())], without: vec![] };
        let judge = Judge::new(vec![edit], facts(brings), "", &before, |w| Ok(texts.iter().map(|t| w(t.0, t.1.clone())).collect())).unwrap();
        let v = judge.judge("s", &[0]).unwrap();
        assert_eq!((v.above, v.sees), (1, 1));
        v.changed.into_values().flatten().map(|w| w.split(' ').next().unwrap_or("").to_string()).collect()
    }
    const OLD: &str = "theorem u : A := b\ntheorem v : A := u\n";
    const NEW: &str = "theorem v : A := N.t\n";
    const NONE: [&str; 0] = [];

    #[test]
    fn a_theorem_nobody_names_changes_nothing() { assert_eq!(why(OLD, NEW, "B\tname\tN.t", "theorem f : A := v"), NONE); }

    #[test]
    fn a_new_syntax_reaches_only_texts_with_its_words() {
        let b = "B\tacts\tLean.Parser.parserExtension\t-\t⋆⋆";
        assert_eq!(why(OLD, NEW, b, "theorem f : A := v"), NONE);
        assert_eq!(why(OLD, NEW, b, "theorem f : A := v ⋆⋆ v"), ["acts"]);
        assert_eq!(why("attribute [-simp] x\ntheorem u : A := b\n", NEW, "B\tname\tN.t", ""), NONE);
    }

    #[test]
    fn unread_modules_and_unknown_extensions_can_change() {
        assert_eq!(why(OLD, NEW, "", ""), ["no"]);
        assert_eq!(why(OLD, NEW, "B\tacts\tsome\t-\t?", ""), ["acts"]);
    }

    #[test]
    fn instances_act_unless_a_key_is_new_or_the_scope_is_closed() {
        assert_eq!(why(OLD, NEW, "B\tacts\tinst\t-\tN.i\tAdd\tNat", ""), ["acts"]);
        assert_eq!(why(OLD, NEW, "B\tname\tN.C\nB\tacts\tinst\t-\tN.i\tN.C\tNat", ""), NONE);
        assert_eq!(why(OLD, NEW, "B\tacts\tinst\tN\tN.i\tAdd", ""), NONE);
        assert_eq!(why(OLD, NEW, "B\tacts\tinst\tN\tN.i\tAdd", "open N in\ntheorem f : A := v"), ["acts"]);
    }

    /// The remaining lemmas may speak of the other definition now, so its instances can meet a goal.
    #[test]
    fn a_new_key_is_no_excuse_when_a_definition_was_swapped() {
        assert_eq!(why("def C := 1\ntheorem v : C := b\n", "theorem v : N.C := b\n", "B\tname\tN.C\nB\tacts\tinst\t-\tN.i\tN.C", ""), ["acts"]);
    }

    #[test]
    fn names_are_found_through_namespaces_and_dots() {
        assert_eq!(why(OLD, NEW, "B\tname\tN.t", "open N\ntheorem f : A := t"), ["name"]);
        assert_eq!(why(OLD, NEW, "B\tname\tN.t", "namespace N\ntheorem f : A := t"), ["name"]);
        assert_eq!(why(OLD, NEW, "B\tname\tN.t", "theorem f : A := t"), NONE);
        assert_eq!(why(OLD, NEW, "B\tname\tN.t", "def N := 1\ntheorem f : A := (x).t"), ["name"]);
        assert_eq!(why(OLD, NEW, "B\tname\tN.t", "theorem f : A := u"), ["gone"]);
    }

    #[test]
    fn a_name_twice_a_search_and_an_instance_that_goes() {
        assert_eq!(why(OLD, NEW, "B\tname\tN.t", "theorem N.t : A := v"), ["name", "twice"]);
        assert_eq!(why(OLD, NEW, "B\tname\tN.instAddX", "namespace N\ninstance : Add X := v"), ["twice"]);
        assert_eq!(why(OLD, NEW, "B\tname\tN.t", "example : A := by exact?"), ["search"]);
        assert_eq!(why("instance i : A := b\n", NEW, "B\tname\tN.t", ""), ["takes"]);
        assert_eq!(why("namespace N\n@[scoped simp] theorem i : A := b\nend N\n", NEW, "B\tname\tN.t", ""), NONE);
        assert_eq!(why("namespace N\nnoncomputable scoped instance i : A := b\nend N\n", NEW, "B\tname\tN.t", ""), NONE);
        assert_eq!(why("namespace N\n@[scoped simp] theorem i : A := b\nend N\n", NEW, "B\tname\tN.t", "open N\n"), ["takes"]);
        let merged = |b: &str| {
            let mut f = facts("B\tacts\tinst\t-\tN.i\tM.C\nB\tname\tM.C\nB\tname\tN.t\n");
            f.twins.insert("i".into(), b.into());
            let (e, text) = whole("s", vec![("U.lean".into(), "instance i : A := b\n".into(), Some(NEW.into()))]);
            let judge = Judge::new(vec![e], f, "", &text, |w| Ok(vec![w("B.lean", String::new()), w("U.lean", String::new()), w("F.lean", "import U\n".into())])).unwrap();
            judge.judge("s", &[0]).unwrap().changed.len()
        };
        assert_eq!((merged("N.i"), merged("N.t")), (0, 1));
    }

    /// Files as (path, before, after); F is what can change in F.lean, with the facts of B.lean and C.lean.
    fn two(files: &[(&str, &str, &str)], sets: &[&[usize]], brings: &str) -> Vec<String> {
        let edits = sets.iter().map(|s| whole("s", s.iter().map(|&i| (files[i].0.into(), files[i].1.into(), Some(files[i].2.into()))).collect()).0).collect();
        let before = files.iter().map(|f| (f.0.to_string(), f.1.to_string())).collect();
        let judge = Judge::new(edits, facts(brings), "", &before, |w| Ok(files.iter().map(|f| w(f.0, f.1.to_string())).collect())).unwrap();
        judge.judge("all", &(0..sets.len()).collect::<Vec<_>>()).unwrap().changed.into_values().flatten().collect()
    }

    /// U swaps a definition for one of B, V only gets a theorem of C: what is keyed on B's definition can meet a goal, what is keyed on C's cannot.
    #[test]
    fn a_swapped_definition_excuses_only_what_comes_with_its_successor() {
        let files = [("B.lean", "def N.C := 1\n", ""), ("C.lean", "def M.C := 1\ntheorem M.t : A := b\n", ""), ("U.lean", "def C := 1\ntheorem u : C := b\n", "import B\ntheorem u : N.C := b\n"), ("V.lean", "theorem v : A := b\n", "import C\ntheorem w : A := M.t\n"), ("F.lean", "import U\nimport V\n", "")];
        let b = "B\tname\tN.C\nB\tacts\tinst\t-\tN.i\tN.C\n";
        let c = "C\tname\tM.C\nC\tacts\tinst\t-\tM.i\tM.C\n";
        assert_eq!(two(&files, &[&[2], &[3]], &format!("{b}{c}")), ["acts inst N.i (B)"]);
        // both in one set, as in a commit: C's lemma can be about the successor too, so nothing is excused
        assert_eq!(two(&files, &[&[2, 3]], &format!("{b}{c}")).len(), 2);
        // F does not see the file the definition went from: none of its goals held it
        let mut apart = files;
        apart[4].1 = "import V\n";
        assert_eq!(two(&apart, &[&[2], &[3]], &format!("{b}{c}")), NONE);
    }

    /// F loads A before B; when U below it imports B, B comes first, though F sees nothing new.
    #[test]
    fn an_import_seen_before_can_turn_two_instances() {
        let run = |b: &str, new: &str| {
            let files = [("A.lean", "instance a : K Nat := x\n", ""), ("B.lean", b, ""), ("U.lean", "theorem u : A := b\n", new), ("F.lean", "import U\nimport A\nimport B\n", "")];
            let edit = whole("s", vec![("U.lean".into(), files[2].1.into(), Some(new.into()))]).0;
            let before = files.iter().map(|f| (f.0.to_string(), f.1.to_string())).collect();
            let judge = Judge::new(vec![edit], Facts::default(), "", &before, |w| Ok(files.iter().map(|f| w(f.0, f.1.to_string())).collect())).unwrap();
            let v = judge.judge("s", &[0]).unwrap();
            (v.sees, v.order.0, v.order.1.len())
        };
        assert_eq!(run("instance b : K Nat := y\n", "import B\n"), (0, 1, 1));
        assert_eq!(run("instance b {X : Type} : K X := y\n", "import B\n"), (0, 1, 1));
        assert_eq!(run("instance b : K Real := y\n", "import B\n"), (0, 1, 0));
        assert_eq!(run("instance b : K Nat := y\n", "import A\n"), (0, 0, 0));
    }

    /// Without the module of its successor a swapped definition opens all new modules of the commit; this is counted, so that nobody takes the wide list for the right one.
    #[test]
    fn a_successor_without_a_home_widens_the_list_and_is_counted() {
        let files = [("B.lean", "def N.C := 1\n"), ("C.lean", "def M.C := 1\n"), ("U.lean", "def C := 1\ntheorem u : C := b\n"), ("F.lean", "import U\n")];
        let run = |brings: &str| {
            let mut f = facts(brings);
            f.twins.insert("C".into(), "N.C".into());
            let (e, _) = whole("s", vec![("U.lean".into(), files[2].1.into(), Some("import B\nimport C\ntheorem u : N.C := b\n".into()))]);
            let before = files.iter().map(|f| (f.0.to_string(), f.1.to_string())).collect();
            let v = Judge::new(vec![e], f, "", &before, |w| Ok(files.iter().map(|f| w(f.0, f.1.to_string())).collect())).unwrap().judge("s", &[0]).unwrap();
            (v.changed.values().flatten().filter(|w| w.starts_with("acts")).count(), v.homeless)
        };
        let c = "C\tname\tM.C\nC\tacts\tinst\t-\tM.i\tM.C\n";
        assert_eq!(run(&format!("B\tname\tN.C\n{c}")), (0, 0));
        assert_eq!(run(&format!("B\tname\tN.X\n{c}")), (1, 1));
    }

    #[test]
    fn an_import_that_goes_or_was_seen_before_brings_nothing() {
        let b = "B\tacts\tinst\t-\tN.i\tAdd";
        let files = |old, new| [("B.lean", "theorem N.t : A := b\n", ""), ("G.lean", "import B\n", ""), ("U.lean", old, new), ("F.lean", "import U\n", "")];
        assert_eq!(two(&files("import G\n", "import B\n"), &[&[2]], b), NONE);
        assert_eq!(two(&files("\n", "import B\n"), &[&[2]], b).len(), 1);
        assert_eq!(two(&files("import B\n", "\n"), &[&[2]], b), NONE);
    }
}
