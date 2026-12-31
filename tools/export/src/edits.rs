//! The finished edits for the sets that `stretch` picks: which text goes, which words of the users change, what they import and open. One set is one
//! unit: a planner that cannot compile a part of it puts back all of it. The places are bytes of the untouched text, and say what stands there.
use crate::Res;
use crate::compare::last_part;
use crate::source::{Command, SourceFile, in_word};
use crate::stretch::{Answer, State, World};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Place { pub file: String, pub start: usize, pub end: usize, pub put: String }

/// A line `open NS (a b)`, put at `at`; in force until `until`.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Open { pub file: String, pub at: usize, pub until: usize, pub line: String }

#[derive(Default)]
pub struct Set {
    pub places: BTreeSet<Place>,
    pub opens: Vec<Open>,
    /// File, module.
    pub imports: BTreeSet<(String, String)>,
    /// Files that become empty and stay, since others import them.
    pub stay: BTreeSet<String>,
    pub goes: BTreeSet<String>,
    pub names: Vec<String>,
    pub notes: BTreeSet<String>,
    /// Why nothing of it is done.
    pub held: BTreeSet<String>,
    /// Private ones that others cite now.
    pub public: BTreeSet<u32>,
}

/// What Lean says about the declarations of a file: name, first and last place (line from 0, column in UTF-16 units). Lean lists a declaration there only
/// if a constant is named inside it; of the others it still gives the place of the name (`names`).
#[derive(Default)]
pub struct Places { pub whole: Vec<(String, [usize; 4])>, pub names: HashMap<String, [usize; 4]> }
pub type Ranges = HashMap<String, Places>;

/// As the source writes it: without «» and the prefix of private names.
fn plain(n: &str) -> String {
    n.rsplit_once(".0.").map_or(n, |x| x.1).chars().filter(|c| !matches!(c, '«' | '»')).collect()
}

/// `MODULE.ilean` files in the folders (`A:B`, the first that has it), as the builder leaves them.
pub fn ranges(dir: &str, wanted: &BTreeSet<&str>) -> Res<Ranges> {
    let mut out = Ranges::new();
    for m in wanted {
        let Some(text) = dir.split(':').find_map(|d| std::fs::read_to_string(format!("{d}/{m}.ilean")).ok()) else { continue };
        out.insert(m.to_string(), decls(&serde_json::from_str(&text)?).ok_or_else(|| format!("{m}.ilean: no `decls`"))?);
    }
    Ok(out)
}

pub fn decls(ilean: &Value) -> Option<Places> {
    let four = |r: &Value| [0, 1, 2, 3].map(|i| r[i].as_u64().unwrap_or(u64::MAX) as usize);
    let name = |k: &str| serde_json::from_str::<Value>(k).ok()?["c"]["n"].as_str().map(plain);
    Some(Places {
        whole: ilean["decls"].as_object()?.iter().map(|(n, r)| (n.clone(), four(r))).collect(),
        names: ilean["references"].as_object()?.iter().filter(|(_, v)| v["definition"].is_array()).filter_map(|(k, v)| Some((name(k)?, four(&v["definition"])))).collect(),
    })
}

/// A difference between the commands read from the text and what Lean says: its kind, the declaration, details.
pub type Difference = (&'static str, String, String);

/// `place`: Lean's place is not in this text (another text was compiled); `crosses`: a declaration of Lean's that no command holds whole; `begins`, `ends`:
/// a command that is longer than its declaration by more than `... in` in front; `unknown`: a name that Lean does not have in this command.
pub fn differences(file: &SourceFile, lean: &Places) -> Vec<Difference> {
    let lines: Vec<usize> = std::iter::once(0).chain(file.text.match_indices('\n').map(|x| x.0 + 1)).collect();
    let byte = |line: usize, column: usize| {
        let from = *lines.get(line)?;
        let mut units = 0;
        for (i, c) in file.text[from..].char_indices() {
            if units >= column { return Some(from + i) }
            if c == '\n' { return None }
            units += c.len_utf16();
        }
        (units >= column).then_some(file.text.len())
    };
    let by: HashMap<String, &[usize; 4]> = lean.whole.iter().map(|(n, r)| (plain(n), r)).collect();
    let mut out = vec![];
    for (n, r) in &lean.whole {
        let lines = format!("lines {} to {}", r[0] + 1, r[2] + 1);
        match (byte(r[0], r[1]), byte(r[2], r[3])) {
            (Some(a), Some(b)) => if !file.items.iter().any(|i| i.command != Command::Context && i.start <= a && b <= i.end) { out.push(("crosses", n.clone(), lines)) },
            _ => out.push(("place", n.clone(), lines)),
        }
    }
    for i in file.items.iter().filter(|i| !i.names.is_empty()) {
        for n in &i.names {
            let lines = format!("lines {} to {}", i.first_line, i.last_line);
            let Some(r) = by.get(n.as_str()) else {
                let head = lean.names.get(n).and_then(|r| Some((byte(r[0], r[1])?, byte(r[2], r[3])?)));
                if !head.is_some_and(|(a, b)| i.start <= a && b <= i.end) { out.push(("unknown", n.clone(), lines)) }
                continue
            };
            let (Some(a), Some(b)) = (byte(r[0], r[1]), byte(r[2], r[3])) else { continue };
            if i.command == Command::Other("alias") { continue }
            let front = file.code[i.start..a.max(i.start)].trim();
            let lines = format!("{lines}, for Lean {} to {}", r[0] + 1, r[2] + 1);
            if !(front.is_empty() || front.ends_with(" in") || front.ends_with("\nin")) { out.push(("begins", n.clone(), lines.clone())) }
            if b != i.end { out.push(("ends", n.clone(), lines)) }
        }
    }
    out
}

/// The first of them, in words.
pub fn disagree(file: &SourceFile, lean: &Places) -> Option<String> {
    differences(file, lean).into_iter().next().map(|(k, n, l)| match k {
        "place" => format!("{n}: Lean's place is not in this text"),
        "crosses" => format!("{n}: no command holds {l}"),
        "unknown" => format!("{n}: Lean does not know it"),
        _ => format!("{n}: begins or ends elsewhere for Lean, {l}"),
    })
}

/// `export ranges TREE ILEANS OUT`: the check for every file of the tree that has an `.ilean`; the differences go to OUT (file, kind, name, details).
pub fn check(tree: &str, ileans: &str, out: &str) -> Res {
    let (mut rows, mut files, mut declarations, mut without, mut wrong) = (vec![], 0, 0, 0, 0);
    let mut all: Vec<String> = std::fs::read_dir(ileans)?.filter_map(|e| e.ok()?.file_name().to_str()?.strip_suffix(".ilean").map(String::from)).collect();
    all.sort();
    for m in all {
        let path = format!("{}.lean", m.replace('.', "/"));
        let Ok(text) = std::fs::read_to_string(format!("{tree}/{path}")) else { without += 1; continue };
        let one = ranges(ileans, &BTreeSet::from([m.as_str()]))?;
        if !one.contains_key(&m) { without += 1; continue } // taken away meanwhile
        let f = crate::source::read(&path, text);
        files += 1;
        declarations += one[&m].whole.len();
        let found = differences(&f, &one[&m]);
        wrong += usize::from(!found.is_empty());
        rows.extend(found.into_iter().map(|(k, n, l)| format!("{path}\t{k}\t{n}\t{l}\n")));
    }
    println!("{files} files with {declarations} declarations of Lean's compared, {} differences in {wrong} files; {without} .ilean without a file in the tree", rows.len());
    Ok(std::fs::write(out, rows.concat())?)
}

/// The end of a command with the empty lines behind it.
fn with_blank_lines(text: &str, end: usize) -> usize {
    let rest = &text[end..];
    let space = rest.len() - rest.trim_start().len();
    let to = rest[..space].rfind('\n').map_or(end, |i| end + i + 1);
    if space == rest.len() { text.len() } else { to }
}

/// The words of `code`, with their dots: place, word. `x.y`, `.y` behind a bracket.
fn words(code: &str) -> Vec<(usize, &str)> {
    let (mut out, mut from) = (vec![], None);
    for (i, c) in code.char_indices().chain([(code.len(), ' ')]) {
        let part = in_word(c) || matches!(c, '«' | '»');
        match from {
            None if part || c == '.' && code[i + 1..].starts_with(|c: char| c.is_alphabetic() || c == '_') => from = Some(i),
            Some(f) if !part && !(c == '.' && code[i + 1..].starts_with(|c: char| in_word(c) || c == '«')) => { out.push((f, &code[f..i])); from = None }
            _ => {}
        }
    }
    out
}

/// The namespace and those around it, the inner ones first, last the empty one.
fn around(space: &str) -> Vec<&str> {
    let mut v = vec![];
    let mut s = space;
    while !s.is_empty() { v.push(s); s = s.rsplit_once('.').map_or("", |x| x.0); }
    v.push("");
    v
}

fn join(a: &str, b: &str) -> String {
    if a.is_empty() { b.into() } else { format!("{a}.{b}") }
}

/// Where a command stands: its namespace, what is opened there, and the scopes around it with their first and last byte.
#[derive(Clone, Default)]
struct Scope { opens: Vec<String>, scopes: Vec<(usize, usize)> }

/// `open A B`, `open A (x)`: the namespaces opened, names listed one by one.
fn opened(command: &str) -> (Vec<String>, Vec<String>) {
    let (mut whole, mut listed) = (vec![], vec![]);
    let rest = command.trim_start().trim_start_matches("open").trim_start().trim_start_matches("scoped ");
    let rest = rest.split(" in").next().unwrap_or("");
    match rest.split_once('(') {
        Some((ns, names)) => listed.extend(names.split(')').next().unwrap_or("").split_whitespace().map(|n| join(ns.trim(), n))),
        None => whole.extend(rest.split(" hiding").next().unwrap_or("").split(" renaming").next().unwrap_or("").split_whitespace().map(String::from)),
    }
    (whole, listed)
}

fn scopes(f: &SourceFile) -> Vec<Scope> {
    let mut open: Vec<Vec<String>> = vec![vec![]];
    let mut at: Vec<(usize, usize)> = vec![(f.items.iter().find(|i| !header(f, i)).map_or(f.text.len(), |i| i.start), f.text.len())];
    let mut out: Vec<Scope> = vec![];
    let mut ends: Vec<(usize, usize)> = vec![]; // start of a scope, its end
    for i in &f.items {
        let code = f.code[i.start..i.end].trim();
        let word = code.split_whitespace().find(|w| !matches!(*w, "noncomputable" | "public" | "meta")).unwrap_or("");
        let depth = || code.split_whitespace().nth(1).map_or(1, |n| n.split('.').count());
        if i.command == Command::Context {
            match word {
                "namespace" | "section" | "mutual" => (0..if word == "mutual" { 1 } else { depth() }).for_each(|_| { open.push(vec![]); at.push((i.end, 0)) }),
                "end" => (0..depth()).for_each(|_| if at.len() > 1 { open.pop(); ends.extend(at.pop().map(|a| (a.0, i.start))); }),
                "open" => { let (a, b) = opened(code); let top = open.len() - 1; open[top].extend(a); open[top].extend(b.into_iter().map(|n| format!("({n}"))); }
                _ => {}
            }
        }
        out.push(Scope { opens: open.iter().flatten().cloned().collect(), scopes: at.clone() });
    }
    let ends: HashMap<usize, usize> = ends.into_iter().collect();
    for s in &mut out { s.scopes.iter_mut().filter(|x| x.1 == 0).for_each(|x| x.1 = ends.get(&x.0).copied().unwrap_or(f.text.len())); }
    out
}

fn header(f: &SourceFile, i: &crate::source::Item) -> bool {
    let code = f.code[i.start..i.end].trim_start();
    ["import ", "public import ", "meta import ", "public meta import ", "module", "prelude"].iter().any(|w| code.starts_with(w))
}

/// A word that is written new: file, scopes, place, the name it gets as short as it stood, and the namespace to open for that.
struct New { file: u32, start: usize, end: usize, short: String, space: String, full: String, scopes: Vec<(usize, usize)>, candidates: Vec<String>, seen: bool }

pub struct Writer<'a> {
    w: &'a World,
    /// Over all sets: what goes is cited as ...
    to: HashMap<u32, u32>,
    gone: HashSet<u32>,
    lean: Ranges,
    /// Files that the sets before make a file import.
    added: HashMap<u32, BTreeSet<u32>>,
    of: HashMap<&'a str, u32>,
}

impl<'a> Writer<'a> {
    pub fn new(w: &'a World, sets: &[Answer], lean: Ranges) -> Writer<'a> {
        let gone: HashSet<u32> = sets.iter().flat_map(|a| a.set.iter().flat_map(|&f| w.all(f)).filter(|d| !a.stays.contains(d) && w.item(*d).command != Command::Context)).collect();
        let first: HashMap<u32, u32> = sets.iter().flat_map(|a| a.cited.iter().map(|(&d, &t)| (d, t))).collect();
        let last = |mut t: u32| { while gone.contains(&t) && let Some(&n) = first.get(&t) { t = n } t };
        let to = first.iter().map(|(&d, &t)| (d, last(t))).collect();
        Writer { w, to, gone, lean, added: HashMap::new(), of: w.files.iter().enumerate().map(|(i, f)| (f.module.as_str(), i as u32)).collect() }
    }

    /// Does `from` see `to`, by the imports of today and those that are added?
    fn reaches(&self, from: u32, to: u32) -> bool {
        let (mut seen, mut todo) = (HashSet::new(), vec![from]);
        while let Some(f) = todo.pop() {
            if f == to || self.w.sees.has(f, to) { return true }
            // files with new imports that `f` sees
            todo.extend(self.added.iter().filter(|(e, _)| **e == f || self.w.sees.has(f, **e)).flat_map(|x| x.1).copied().filter(|h| seen.insert(*h)));
        }
        false
    }

    /// The edits of each set, in their order. `names`: every full name of the source and the library that ends in one of the given ones.
    pub fn write(&mut self, state: &State, sets: &[Answer], names: impl FnOnce(&HashSet<String>) -> Res<HashSet<String>>) -> Res<Vec<Set>> {
        let _ = state;
        let mut out: Vec<(Set, Vec<New>)> = sets.iter().map(|a| self.one(a)).collect();
        let mut ask: HashSet<String> = out.iter().flat_map(|x| &x.1).flat_map(|n| n.candidates.iter().cloned()).collect();
        ask.extend(out.iter().flat_map(|x| &x.0.public).map(|&t| self.w.name(t)));
        let there = names(&ask)?;
        for (s, news) in &mut out { self.shorten(s, news, &there); }
        for s in out.iter_mut().map(|x| &mut x.0) {
            for (f, m) in s.imports.clone() {
                let (f, h) = (self.w.of[&f], self.of[m.as_str()]);
                if h == f || self.reaches(h, f) { s.held.insert(format!("a circle of imports: {} would import {m}", self.w.path(f))); } else { self.added.entry(f).or_default().insert(h); }
            }
        }
        // Lean takes no second declaration of a name, private or not, where the one made public is seen
        for s in out.iter_mut().map(|x| &mut x.0) {
            for t in s.public.clone() {
                let (name, home) = (self.w.name(t), self.w.file[t as usize]);
                let twin = (0..self.w.file.len() as u32).find(|&d| d != t && !self.gone.contains(&d) && self.w.item(d).names.contains(&name) && self.reaches(self.w.file[d as usize], home));
                if let Some(d) = twin { s.held.insert(format!("{name} would be public, and {} has the name too", self.w.path(self.w.file[d as usize]))); }
                else if there.contains(&name) && !(0..self.w.file.len() as u32).any(|d| self.w.item(d).names.contains(&name)) { s.held.insert(format!("{name} would be public, and the library has the name")); }
            }
        }
        Ok(out.into_iter().map(|x| x.0).collect())
    }

    fn one(&self, a: &Answer) -> (Set, Vec<New>) {
        let (w, mut s, mut news) = (self.w, Set::default(), vec![]);
        let inside: HashSet<u32> = a.set.iter().copied().collect();
        let goes = |d: u32| self.gone.contains(&d) && inside.contains(&w.file[d as usize]);
        for &f in &a.set {
            let file = &w.files[f as usize];
            match self.lean.get(&file.module) {
                Some(l) => _ = disagree(file, l).map(|x| s.held.insert(format!("the text is read in another way than by Lean: {}: {x}", file.path))),
                None => _ = s.notes.insert(format!("places not compared with Lean's: {}", file.path)),
            }
            let there: Vec<u32> = w.all(f).filter(|&d| w.item(d).command != Command::Context).collect();
            s.names.extend(there.iter().filter(|&&d| goes(d)).flat_map(|&d| w.item(d).names.clone()));
            let mut cut = |start: usize, end: usize| { s.places.insert(Place { file: file.path.clone(), start, end, put: String::new() }); };
            if a.whole.contains(&f) {
                cut(0, file.text.len());
                s.goes.insert(file.path.clone());
            } else if there.iter().all(|&d| goes(d)) {
                cut(file.items.iter().filter(|i| header(file, i)).map(|i| with_blank_lines(&file.text, i.end)).max().unwrap_or(0), file.text.len());
                s.stay.insert(file.path.clone());
            } else {
                for d in w.all(f) {
                    let i = w.item(d);
                    if goes(d) || i.command == Command::Context && self.about_gone(file, i, &|d| goes(d), a) { cut(i.start, with_blank_lines(&file.text, i.end)); }
                }
            }
        }
        // whoever names something of it: the users, what stays, and code that nothing uses in other files above
        let mut ends: HashMap<&str, Vec<u32>> = HashMap::new();
        for &d in a.set.iter().flat_map(|&f| w.all(f)).filter(|d| goes(*d) || a.cited.contains_key(d)).collect::<Vec<_>>().iter() { w.item(d).names.iter().for_each(|n| ends.entry(last_part(n)).or_default().push(d)); }
        let written: BTreeSet<u32> = a.users.union(&a.written).copied().collect();
        for f in 0..w.files.len() as u32 {
            let user = written.contains(&f);
            if a.whole.contains(&f) || !user && (inside.contains(&f) || !a.set.iter().any(|&g| w.sees.has(f, g))) { continue }
            self.file(a, f, user, &ends, &goes, &mut s, &mut news);
        }
        if let Some(d) = a.cited.keys().map(|d| self.to[d]).find(|t| self.gone.contains(t)) { s.held.insert(format!("the equal one goes as well: {}", w.name(d))); }
        (s, news)
    }

    /// `attribute [simp] a b` where all of `a b` go.
    fn about_gone(&self, file: &SourceFile, i: &crate::source::Item, goes: &dyn Fn(u32) -> bool, a: &Answer) -> bool {
        let Some((_, names)) = file.code[i.start..i.end].trim_start().strip_prefix("attribute").and_then(|c| c.split_once(']')) else { return false };
        let gone: HashSet<&str> = a.set.iter().flat_map(|&f| self.w.all(f)).filter(|&d| goes(d)).flat_map(|d| self.w.item(d).names.iter().map(String::as_str)).collect();
        names.split_whitespace().next().is_some() && names.split_whitespace().all(|n| around(&i.space).iter().any(|s| gone.contains(join(s, n).as_str())))
    }

    #[allow(clippy::too_many_arguments)]
    fn file(&self, a: &Answer, f: u32, user: bool, ends: &HashMap<&str, Vec<u32>>, goes: &dyn Fn(u32) -> bool, s: &mut Set, news: &mut Vec<New>) {
        let (w, file) = (self.w, &self.w.files[f as usize]);
        let mut frames: Option<Vec<Scope>> = None;
        for u in w.all(f).filter(|&u| !goes(u)) {
            let (item, used) = (w.item(u), w.used[u as usize]);
            if !user && used { continue }
            let code = &file.code[item.start..item.end];
            let needs = &w.needs[u as usize];
            // what the proof term cites, whether or not a word says so
            let cites: Vec<u32> = needs.iter().copied().filter(|q| a.cited.contains_key(q)).collect();
            let found = words(code);
            if cites.is_empty() && !found.iter().any(|x| x.1.split('.').any(|p| ends.contains_key(p))) { continue }
            let scope = &frames.get_or_insert_with(|| scopes(file))[(u - w.from[f as usize]) as usize];
            if item.command == Command::Context && code.trim_start().starts_with("open") || code.trim_start().starts_with("export") {
                if opened(code).1.iter().any(|n| ends.get(last_part(n)).is_some_and(|v| v.iter().any(|&d| goes(d) && w.item(d).names.iter().any(|m| m.ends_with(n.as_str()))))) { s.held.insert(format!("{}:{} opens it by its name", file.path, item.first_line)); }
                continue;
            }
            let mut opens = scope.opens.clone();
            let mut skip = vec![]; // `open ... in` inside
            for (i, _) in code.match_indices("open ").filter(|(i, _)| code[..*i].chars().next_back().is_none_or(|c| !in_word(c) && c != '.')) {
                let to = code[i..].find(" in").map_or(code.len(), |k| i + k);
                let (x, y) = opened(&code[i..to]);
                opens.extend(x.into_iter().chain(y.into_iter().map(|n| format!("({n}"))));
                skip.push(i..to);
            }
            let spaces = around(&item.space);
            let own: HashSet<&str> = w.all(f).flat_map(|d| w.item(d).names.iter().map(String::as_str)).chain(needs.iter().filter(|q| !a.cited.contains_key(q) && !goes(**q)).flat_map(|&q| w.item(q).names.iter().map(String::as_str))).collect();
            let gone: HashMap<&str, u32> = found.iter().flat_map(|x| x.1.split('.')).filter_map(|p| ends.get(p)).flatten().flat_map(|&d| w.item(d).names.iter().map(move |n| (n.as_str(), d))).collect();
            // full names that the first `i` parts can have, the nearest first
            let full = |short: &str| -> Vec<String> {
                let mut v: Vec<String> = spaces.iter().map(|n| join(n, short)).collect();
                for o in &opens {
                    match o.strip_prefix('(') {
                        Some(n) => { let first = short.split('.').next().unwrap_or(""); if last_part(n) == first { v.extend(spaces.iter().map(|x| join(x, &join(n.rsplit_once('.').map_or("", |x| x.0), short)))); } }
                        None => v.extend(spaces.iter().map(|x| join(x, &join(o, short)))),
                    }
                }
                v
            };
            let mut said = HashSet::new();
            let mut later = vec![];
            for (at, word) in found.iter().copied().filter(|x| !skip.iter().any(|r| r.contains(&x.0))) {
                let parts: Vec<&str> = word.split('.').collect();
                let mut hit = None;
                if !word.starts_with('.') {
                    let (word, rooted) = word.strip_prefix("_root_.").map_or((word, false), |r| (r, true));
                    let parts: Vec<&str> = word.split('.').collect();
                    for n in (1..=parts.len()).rev() {
                        let short = parts[..n].join(".");
                        let names = if rooted { vec![short.clone()] } else { full(&short) };
                        let Some(name) = names.iter().find(|x| own.contains(x.as_str()) || gone.contains_key(x.as_str())) else { continue };
                        if !own.contains(name.as_str()) || a.set.contains(&f) && gone.contains_key(name.as_str()) { hit = gone.get(name.as_str()).map(|&d| (d, n, short.len() + if rooted { 7 } else { 0 })); }
                        break;
                    }
                }
                let Some((d, n, long)) = hit else {
                    // `x.foo`, `.foo`: found by the type of `x`
                    later.extend(parts.iter().enumerate().skip(1).filter(|(_, p)| ends.contains_key(*p)).map(|(k, p)| (at + parts[..k].iter().map(|x| x.len() + 1).sum::<usize>(), *p)));
                    continue;
                };
                let before = code[..at].trim_end();
                let bound = |b: &str, code: &str, at: usize| {
                    let last = b.rsplit(|c: char| !in_word(c) && c != '∀' && c != '∃' && c != 'λ').next().unwrap_or("");
                    matches!(last, "fun" | "λ" | "∀" | "∃" | "intro" | "intros" | "rintro" | "obtain" | "let" | "have" | "set") || b.ends_with(['(', '{', '⦃']) && code[at..].trim_start().starts_with(':')
                };
                let argument = before.ends_with('(') && code[at + word.len()..].trim_start().starts_with(":=");
                if argument { continue }
                let one = !word.contains('.');
                if one && bound(before, code, at + word.len()) { s.held.insert(format!("{}:{} has a local name `{word}` like one that changes", file.path, item.first_line)); continue }
                let bracket = before.rfind('[').is_some_and(|i| !before[i..].contains(']'));
                if one && used && !needs.contains(&d) && !bracket { s.notes.insert(format!("{}: `{word}` is taken for a local name", file.path)); continue }
                if !a.cited.contains_key(&d) {
                    s.held.insert(format!("{}:{} {} names {}, which goes and has no equal", file.path, item.first_line, if used { "in passing" } else { "in unused code" }, w.name(d)));
                    continue;
                }
                said.insert(d);
                let t = self.to[&d];
                let (old, k) = (&w.item(d).names, w.item(d).names.iter().position(|x| gone.get(x.as_str()) == Some(&d)).unwrap_or(0));
                let Some(new) = w.item(t).names.get(k).filter(|_| old.len() == w.item(t).names.len()) else { s.held.insert(format!("the equal one of {} has no name", w.name(d))); continue };
                // `foo (x := ..)`: the inputs may have other names there
                let line = code[at..].split('\n').next().unwrap_or("");
                for x in line.match_indices(":=").filter_map(|(i, _)| line[..i].trim_end().rsplit_once('(').map(|x| x.1)).filter(|x| !x.is_empty() && x.chars().all(in_word)) {
                    let head = |d: u32| { let i = w.item(d); let c = &w.files[w.file[d as usize] as usize].code[i.start..i.end]; words(c.split(":=").next().unwrap_or("")).iter().any(|y| y.1 == x) };
                    if head(d) && !head(t) { s.held.insert(format!("{}:{} writes `({x} := ..)`, which {new} does not have", file.path, item.first_line)); }
                }
                let parts: Vec<&str> = new.split('.').collect();
                let k = parts.len().saturating_sub(n);
                let (space, short) = (parts[..k].join("."), parts[k..].join("."));
                let seen = spaces.contains(&space.as_str()) || opens.iter().any(|o| *o == space);
                let candidates = if space.is_empty() { vec![] } else { full(parts[k]) };
                news.push(New { file: f, start: item.start + at, end: item.start + at + long, short, space, full: new.clone(), scopes: scope.scopes.clone(), candidates, seen });
                self.import(f, t, s);
            }
            for (at, p) in later {
                let of: Vec<u32> = ends[p].iter().copied().filter(|d| cites.contains(d)).collect();
                let [d] = of[..] else {
                    if !of.is_empty() && of.iter().any(|&d| last_part(&w.name(self.to[&d])) != p) { s.held.insert(format!("{}:{} `.{p}` can mean two that change", file.path, item.first_line)); }
                    continue;
                };
                let (old, new) = (w.name(d), w.name(self.to[&d]));
                let (type_old, type_new) = (old.rsplit_once('.').map_or("", |x| x.0), new.rsplit_once('.').map_or("", |x| x.0));
                let follows = type_old == type_new || a.cited.keys().any(|q| w.name(*q) == type_old && w.name(self.to[q]) == type_new);
                if !follows && !said.contains(&d) { s.held.insert(format!("{}:{} `.{p}` is found by its type, and the equal one is {new}", file.path, item.first_line)); }
                if follows && last_part(&new) != p {
                    s.places.insert(Place { file: file.path.clone(), start: item.start + at, end: item.start + at + p.len(), put: last_part(&new).into() });
                }
                said.insert(d);
            }
            for d in cites {
                self.import(f, self.to[&d], s);
                if !said.contains(&d) { s.notes.insert(format!("used without a word: {} in {}", w.name(d), file.path)); }
            }
        }
    }

    /// The file imports the home of `t`; a private `t` is made public.
    fn import(&self, f: u32, t: u32, s: &mut Set) {
        let (w, h) = (self.w, self.w.file[t as usize]);
        if f == h { return }
        s.imports.insert((w.path(f).into(), w.files[h as usize].module.clone()));
        let i = w.item(t);
        if i.private {
            let file = &w.files[h as usize];
            if let Some(k) = file.code[i.start..i.end].find("private ") { s.places.insert(Place { file: file.path.clone(), start: i.start + k, end: i.start + k + 8, put: String::new() }); }
            s.notes.insert(format!("made public: {}", w.name(t)));
            s.public.insert(t);
        }
    }

    /// Short with an `open` line where the short name has one meaning in all of the file, in full elsewhere.
    fn shorten(&self, s: &mut Set, news: &mut Vec<New>, there: &HashSet<String>) {
        let mut files: BTreeMap<u32, Vec<New>> = BTreeMap::new();
        news.drain(..).for_each(|n| files.entry(n.file).or_default().push(n));
        let gone: HashSet<&String> = s.names.iter().collect();
        for (f, news) in files {
            let file = &self.w.files[f as usize];
            let first = |x: &str| x.split('.').next().unwrap_or("").to_string();
            let at: HashSet<usize> = news.iter().map(|n| n.start).collect();
            let other: HashSet<String> = words(&file.code).into_iter().filter(|x| !at.contains(&x.0)).map(|x| first(x.1)).collect();
            let mut from: HashMap<String, BTreeSet<&str>> = HashMap::new();
            news.iter().for_each(|n| _ = from.entry(first(&n.short)).or_default().insert(&n.space));
            let clear = |n: &New| {
                let one = first(&n.short);
                !other.contains(&one) && from[&one].len() == 1 && !n.candidates.iter().any(|c| *c != join(&n.space, &one) && there.contains(c) && !gone.contains(c))
            };
            // `open` holds for all of the file, or for none of it: one name is written in one way
            let unclear: HashSet<String> = news.iter().filter(|n| !clear(n)).map(|n| n.full.clone()).collect();
            let mut open: BTreeMap<&str, (BTreeSet<String>, Vec<&Vec<(usize, usize)>>)> = BTreeMap::new();
            for n in &news {
                let short = n.space.is_empty() || !unclear.contains(&n.full);
                if short && !n.space.is_empty() && !n.seen { let e = open.entry(&n.space).or_default(); e.0.insert(first(&n.short)); e.1.push(&n.scopes); }
                if !short { s.notes.insert(format!("{}: written in full, the short name is not clear: {}", file.path, n.full)); }
                let put = if short { n.short.clone() } else { n.full.clone() };
                if put != file.text[n.start..n.end] { s.places.insert(Place { file: file.path.clone(), start: n.start, end: n.end, put }); }
            }
            for (space, (names, scopes)) in open {
                // the innermost scope that holds all the places
                let shared = (0..).take_while(|&k| scopes.iter().all(|x| x.get(k).is_some() && x[k] == scopes[0][k])).last().unwrap_or(0);
                let (from, until) = scopes[0][shared];
                let at = if shared == 0 { from } else { file.text[from..].find('\n').map_or(file.text.len(), |i| from + i + 1) };
                s.opens.push(Open { file: file.path.clone(), at, until, line: format!("open {space} ({})\n", names.into_iter().collect::<Vec<_>>().join(" ")) });
            }
        }
    }

    /// The set as `auto` reads it.
    pub fn json(&self, id: &str, s: &Set) -> Value {
        let old = |p: &Place| &self.w.files[self.w.of[&p.file] as usize].text[p.start..p.end];
        json!({"id": id, "goes": s.goes, "stay": s.stay, "names": s.names, "held": s.held, "notes": s.notes, "imports": s.imports,
            "places": s.places.iter().map(|p| json!({"file": p.file, "start": p.start, "end": p.end, "old": old(p), "put": p.put})).collect::<Vec<_>>(),
            "opens": s.opens.iter().map(|o| json!({"file": o.file, "at": o.at, "until": o.until, "line": o.line})).collect::<Vec<_>>()})
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::stretch::{NONE, tests::{at, world}};

    /// A declaration with everything around it, between two others; Lean's own places as in an .ilean file.
    const A: &str = "variable (n : Nat)\ntheorem a0 : True := trivial\n\nopen Nat in\n/-- doc -/\n@[simp] theorem a1 :\n    True := by\n  trivial\n\ntheorem a2 : True := trivial\n";

    #[test]
    fn a_declaration_is_read_whole() {
        let f = crate::source::read("A.lean", A.into());
        let lean = |last: usize| Places { names: HashMap::new(), whole: vec![("a0".to_string(), [1, 0, 1, 28]), ("a1".into(), [4, 0, last, 9]), ("a2".into(), [9, 0, 9, 28])] };
        assert_eq!(disagree(&f, &lean(7)), None);
        assert!(disagree(&f, &lean(9)).is_some(), "longer for Lean than the command");
        assert!(disagree(&f, &lean(6)).is_some(), "shorter for Lean");
        let mut across = lean(7);
        across.whole.push(("a9".to_string(), [7, 0, 9, 5]));
        assert!(disagree(&f, &across).is_some(), "one of Lean's lies across two commands");
        // `a1` names no constant: Lean gives the place of its name only
        let mut silent = lean(7);
        silent.whole.remove(1);
        assert_eq!(differences(&f, &silent)[0].0, "unknown");
        silent.names.insert("a1".into(), [5, 16, 5, 18]);
        assert_eq!(disagree(&f, &silent), None);
        silent.names.insert("a1".into(), [9, 8, 9, 10]);
        assert!(disagree(&f, &silent).is_some(), "its name stands in another command");
    }

    #[test]
    fn what_stays_keeps_all_its_lines() {
        let files = [("A.lean", A), ("B.lean", "theorem N.b2 : True := trivial\n"), ("U.lean", "import A\ntheorem u : True := a2\ntheorem v : True := a1\n")];
        let mut w = world(&files, &[&[], &[], &[], &[], &[2], &[1]], &[NONE, NONE, 7, 7, NONE, NONE]);
        let a1 = at(&w, "a1");
        w.frozen[a1 as usize] = true;
        let (s, a) = (w.state(), w.ask(&w.state(), &[0], &|_| false));
        let sets = Writer::new(&w, std::slice::from_ref(&a), Ranges::new()).write(&s, std::slice::from_ref(&a), |_| Ok(HashSet::new())).unwrap();
        assert!(sets[0].held.is_empty());
        let mut text = [A.to_string(), files[2].1.to_string()];
        sets[0].places.iter().rev().for_each(|p| text[usize::from(p.file == "U.lean")].replace_range(p.start..p.end, &p.put));
        assert_eq!(text[0], "variable (n : Nat)\nopen Nat in\n/-- doc -/\n@[simp] theorem a1 :\n    True := by\n  trivial\n\n");
        assert_eq!((text[1].as_str(), sets[0].opens[0].line.as_str()), ("import A\ntheorem u : True := b2\ntheorem v : True := a1\n", "open N (b2)\n"));
    }

    /// The edits of the sets (each a file), the later ones asked after the earlier ones.
    fn edits(w: &World, sets: &[u32]) -> Vec<Set> {
        let mut s = w.state();
        let answers: Vec<Answer> = sets.iter().map(|&f| { let a = w.ask(&s, &[f], &|_| false); w.apply(&mut s, &a); a }).collect();
        let all: HashSet<String> = w.files.iter().flat_map(|f| &f.items).flat_map(|i| i.names.clone()).collect();
        Writer::new(w, &answers, Ranges::new()).write(&s, &answers, |ask| Ok(ask.intersection(&all).cloned().collect())).unwrap()
    }

    fn puts(s: &Set, file: &str) -> Vec<String> {
        s.places.iter().filter(|p| p.file == file).map(|p| p.put.clone()).collect()
    }

    #[test]
    fn a_name_behind_a_dot() {
        let a = ("A.lean", "structure T where\ntheorem T.foo (x : T) : True := trivial\n");
        let u = ("U.lean", "import A\ntheorem u (x : T) : True := x.foo\n");
        let both = |b: &str| world(&[a, ("B.lean", b), u], &[&[], &[0], &[], &[2], &[0, 1]], &[1, 2, 1, 2, NONE]);
        // the type goes to its equal as well: the word behind the dot is found there, under its new name if it has one
        let s = &edits(&both("structure S where\ntheorem S.foo (x : S) : True := trivial\n"), &[0])[0];
        assert_eq!((s.held.len(), puts(s, "U.lean")), (0, vec!["S".to_string()]));
        let s = &edits(&both("structure S where\ntheorem S.bar (x : S) : True := trivial\n"), &[0])[0];
        assert_eq!((s.held.len(), puts(s, "U.lean")), (0, vec!["S".to_string(), "bar".into()]));
        // the type stays where it is, and the equal one belongs to another namespace
        let files = [("T.lean", "structure T where\n"), ("A.lean", "import T\ntheorem T.foo (x : T) : True := trivial\n"), ("B.lean", "import T\ntheorem N.foo (x : T) : True := trivial\n"), ("U.lean", "import A\ntheorem u (x : T) : True := x.foo\n")];
        let s = &edits(&world(&files, &[&[], &[0], &[0], &[0, 1]], &[NONE, 2, 2, NONE]), &[1])[0];
        assert!(s.held.iter().any(|h| h.contains("is found by its type")), "{:?}", s.held);
    }

    #[test]
    fn a_private_equal_is_made_public() {
        let files = [("A.lean", "theorem a : True := trivial\n"), ("B.lean", "/-- doc -/\nprivate theorem b : True := trivial\n"), ("U.lean", "import A\ntheorem u : True := a\n"), ("V.lean", "import U\nprivate theorem c : True := trivial\n")];
        let needs: [&[u32]; 4] = [&[], &[], &[0], &[]];
        let s = &edits(&world(&files, &needs, &[1, 1, NONE, NONE]), &[0])[0];
        assert!(s.held.is_empty() && s.imports.contains(&("U.lean".into(), "B".into())), "{:?}", s.held);
        let cut: Vec<&str> = s.places.iter().filter(|p| p.file == "B.lean").map(|p| &files[1].1[p.start..p.end]).collect();
        assert_eq!((cut, puts(s, "U.lean")), (vec!["private "], vec!["b".to_string()]));
        // a file above has a private one with this name
        let mut clash = files;
        clash[3].1 = "import U\nprivate theorem b : True := trivial\n";
        assert!(!edits(&world(&clash, &needs, &[1, 1, NONE, NONE]), &[0])[0].held.is_empty());
        // the same name in a file that sees nothing of it does no harm
        clash[3].1 = "private theorem b : True := trivial\n";
        assert!(edits(&world(&clash, &needs, &[1, 1, NONE, NONE]), &[0])[0].held.is_empty());
    }

    #[test]
    fn a_named_argument_must_have_its_name_there() {
        let u = ("U.lean", "import A\ntheorem u : True := a (n := 3)\n");
        let with = |b: &str| edits(&world(&[("A.lean", "theorem a (n : Nat) : True := trivial\n"), ("B.lean", b), u], &[&[], &[], &[0]], &[1, 1, NONE]), &[0]).remove(0);
        assert!(with("theorem b (n : Nat) : True := trivial\n").held.is_empty());
        assert!(with("theorem b (m : Nat) : True := trivial\n").held.iter().any(|h| h.contains("(n := ..)")));
    }

    #[test]
    fn no_circle_across_sets() {
        // set A makes U import B; set C makes B's import V import D, which sees U
        let files = [
            ("A.lean", "theorem a : True := trivial\n"), ("C.lean", "theorem c : True := trivial\n"), ("V.lean", "import C\ntheorem v : True := c\n"), ("B.lean", "import V\ntheorem b : True := trivial\n"),
            ("U.lean", "import A\ntheorem u : True := a\n"), ("D.lean", "import U\ntheorem d : True := trivial\n"),
        ];
        let w = world(&files, &[&[], &[], &[1], &[], &[0], &[]], &[1, 2, NONE, 1, NONE, 2]);
        let one = edits(&w, &[1]);
        assert!(one[0].held.is_empty(), "alone it may: {:?}", one[0].held);
        let two = edits(&w, &[0, 1]);
        assert!(two[0].held.is_empty(), "{:?}", two[0].held);
        assert!(two[1].held.iter().any(|h| h.starts_with("a circle of imports")), "{:?}", two[1].held);
    }
}
