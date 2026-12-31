//! Which unused declarations of a part of the repository can go while the rest stays, and whether a plan leaves anything that needs one that goes.
//! A written name counts where it can mean the declaration (`reasons`): by the namespaces around it, also those in the name of the declaration
//! it stands in (`def A.b` sees `A.c` as `c`), by `open`, and not where a binder has the word. So a word alone holds nothing.
use crate::Res;
use crate::bound::{arguments, bound};
use crate::compare::{Names, Place, Sees, Status, THREADS, Tree, cited, fact, last_part, sources};
use crate::meant::Meant;
use crate::reasons::{Cited, Mentions, Tests, held_by_variable, scopes};
use crate::source::{Command, SourceFile};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fmt::Write;
use std::hash::{Hash, Hasher};
use std::path::Path;

/// What the list of unused declarations allows, too.
const TESTS: Tests = Tests { local: true, known: true, ..Tests::PLAIN };

/// Why one that goes is needed: by whom, on which byte of that file, and how.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Need {
    pub by: Place,
    pub at: u32,
    pub how: &'static str,
}

/// Attributes that never lead Lean to the declaration without its name in the text. Every other one may: a tactic, the search for an instance or a command
/// looks for it (`simp`, `fun_prop`, `ext`, `gcongr`, `grind`, ..), and a new one of which nothing is known counts as such.
const HARMLESS: [&str; 22] = ["expose", "reducible", "irreducible", "semireducible", "instance_reducible", "implicit_reducible", "elab_as_elim", "elab_without_expected_type", "deprecated", "nolint", "inherit_doc",
    "stacks", "kerodon", "wikidata", "informal", "match_pattern", "inline", "noinline", "always_inline", "specialize", "nospecialize", "no_expose"];

/// Whether something can find the declaration by its attributes, without a word: 0 no; 1 only as a `simp` theorem, which fits nothing once a type of its
/// statement is gone; 2 yes. A structure or class is found only through itself (`@[ext] structure S` makes theorems about `S`).
/// Terms do not settle it: `dsimp` leaves no trace, nor does a step whose value Lean drops, and the text of a merged proof has no term yet.
fn unseen(item: &crate::source::Item) -> u8 {
    if matches!(item.command, Command::Context | Command::Meta | Command::Other("structure" | "class" | "inductive")) {
        return 0;
    }
    let mut out = 0;
    for a in item.attributes.iter() {
        let (mut depth, mut from) = (0i32, 0);
        let mut parts = vec![];
        for (at, c) in a.char_indices() {
            match c { '(' | '[' | '{' => depth += 1, ')' | ']' | '}' => depth -= 1, ',' if depth == 0 => { parts.push(&a[from..at]); from = at + 1; } _ => {} }
        }
        parts.push(&a[from..]);
        for part in parts {
            let mut words = part.split(|c: char| c.is_whitespace() || "()[]{}!?".contains(c)).filter(|w| !w.is_empty() && !matches!(*w, "local" | "scoped"));
            match words.next() {
                None => {}
                Some(w) if HARMLESS.contains(&w) => {}
                Some("simp") if words.all(|w| matches!(w, "high" | "low" | "default" | "↓" | "↑" | "←" | "-" | "+") || w.chars().all(|c| c.is_ascii_digit())) => out = out.max(1),
                Some(_) => return 2,
            }
        }
    }
    out
}

/// Everything the rules look at.
pub struct World<'a> {
    pub tree: &'a Tree,
    pub sees: &'a Sees,
    pub mentions: &'a Mentions,
    pub meant: &'a Meant,
    /// What the list calls `unused, named in text` may go too. Then the text of used declarations counts as well: a simp list names what no term has.
    pub named: bool,
    /// Whether a theorem that the term of a proved declaration lacks is not needed by its text either (`silent`).
    pub terms: bool,
    /// The used declarations whose own term is in the export: not only one that Lean made for them, and no second file has the name.
    pub proved: HashSet<Place>,
}

/// What a tactic can find by an attribute from inside one file, among what goes. Asked once per file, not once per declaration.
#[derive(Default)]
pub struct Near {
    file: Option<u32>,
    finds: Vec<(Place, u32)>,
}

impl World<'_> {
    fn near<'a>(&self, near: &'a mut Near, f: u32, goes: &HashSet<Place>) -> &'a [(Place, u32)] {
        if near.file != Some(f) {
            let seen = |q: Place| q.0 == f || self.sees.has(f, q.0) && !self.tree.files[q.0 as usize].items[q.1 as usize].private;
            *near = Near { file: Some(f), finds: self.mentions.finds.iter().filter(|x| seen(x.0) && goes.contains(&x.0)).map(|x| (x.0, x.1 as u32)).collect() };
        }
        &near.finds
    }

    fn used(&self, p: Place) -> bool {
        self.tree.status[p.0 as usize][p.1 as usize] == Status::Used
    }

    /// All that `p` needs among `goes`: what its text can mean, and what a tactic in it can find by an attribute.
    fn needs(&self, p: Place, goes: &HashSet<Place>, near: &mut Near) -> Vec<(Place, Need)> {
        let item = |q: Place| &self.tree.files[q.0 as usize].items[q.1 as usize];
        let mut out: Vec<(Place, Need)> = self.meant.within(p.0, item(p).start, item(p).end).filter(|r| r.2 != p && goes.contains(&r.2)).map(|r| (r.2, Need { by: p, at: r.0, how: "by Lean's index" })).collect();
        for e in self.mentions.edges(p).iter().filter(|e| goes.contains(&e.to)) {
            let Some(named) = TESTS.count(e.says) else { continue };
            if self.meant.is(p.0, e.word, e.to).is_none() && (!self.terms || !self.proved.contains(&p) || silent(self.tree, p, e.at as usize, e.to)) {
                out.push((e.to, Need { by: p, at: e.at, how: if named { "named" } else { "perhaps `.name`" } }));
            }
        }
        let uses = self.mentions.uses[p.0 as usize][p.1 as usize];
        if uses > 0 {
            out.extend(self.near(near, p.0, goes).iter().filter(|x| x.1 & uses as u32 > 0 && x.0 != p).map(|x| (x.0, Need { by: p, at: item(p).start as u32, how: "tactic" })));
        }
        out
    }

    /// A line of a file that goes as a whole if nothing else in it stays: only `open`, `variable` and the like, no notation, no `attribute`.
    fn light(&self, f: usize) -> bool {
        const FREE: [&str; 17] = ["import", "module", "namespace", "section", "noncomputable", "public", "meta", "end", "open", "variable", "universe", "set_option", "include", "omit", "p2m_open", "p2m_open_scoped", "p2m_reactivate"];
        let file = &self.tree.files[f];
        file.items.iter().any(|i| i.command != Command::Context) && file.items.iter().all(|i| match i.command {
            Command::Context => file.code[i.start..i.end].split_whitespace().next().is_none_or(|w| FREE.contains(&w) || w == "p2m_export"),
            c => c != Command::Meta,
        })
    }

    /// All that stays. Without `named` no `Used` declaration: for those the list has compared the terms of the proof with the text. The lines of a file of which
    /// nothing stays go with it.
    fn staying(&self, goes: &HashSet<Place>) -> Vec<Place> {
        let mut out = vec![];
        for (f, s) in self.tree.status.iter().enumerate() {
            let stays: Vec<Place> = (0..s.len()).map(|i| (f as u32, i as u32)).filter(|p| !goes.contains(p)).collect();
            if !self.named || stays.iter().any(|p| !self.context(*p)) || !self.light(f) {
                out.extend(stays.into_iter().filter(|&p| self.named || !self.used(p)));
            }
        }
        out
    }

    /// What `silent` rules out although it is written: file and line, the word, what it would be, and the text of the line. To read, not a fault.
    fn dismissed(&self, goes: &HashSet<Place>) -> String {
        let mut out = String::new();
        let mut all: Vec<Place> = self.proved.iter().copied().filter(|p| !goes.contains(p)).collect();
        all.sort_unstable();
        for p in all {
            let file = &self.tree.files[p.0 as usize];
            for e in self.mentions.edges(p).iter().filter(|e| goes.contains(&e.to) && TESTS.count(e.says).is_some()) {
                let at = e.at as usize;
                if self.meant.is(p.0, e.word, e.to).is_none() && !silent(self.tree, p, at, e.to) {
                    let (from, to) = (file.text[..at].rfind('\n').map_or(0, |k| k + 1), file.text[at..].find('\n').map_or(file.text.len(), |k| at + k));
                    let target = &self.tree.files[e.to.0 as usize].items[e.to.1 as usize];
                    writeln!(out, "{}:{}\t{}\t{}\t{}", file.path, file.text[..at].matches('\n').count() + 1, &file.text[e.word.0 as usize..e.word.1 as usize], target.names.join(" "), file.text[from..to].trim()).expect("a string takes all");
                }
            }
        }
        out
    }

    /// DUMP=folder: every need of every declaration and line for one of `want`, and what each one is. nodes.tsv: number, file, first line, last line, code lines,
    /// want, status, kind, light file, context, in the export, changed names, unseen; edges.bin: by, to, byte (u32), how, says, silent, 0 (u8).
    fn dump(&self, want: &HashSet<Place>, path: &Path) -> Res {
        use std::io::Write as _;
        std::fs::create_dir_all(path)?;
        let mut first = vec![0u32];
        self.tree.files.iter().for_each(|f| first.push(first.last().unwrap() + f.items.len() as u32));
        let id = |p: Place| first[p.0 as usize] + p.1;
        let mut nodes = std::io::BufWriter::new(std::fs::File::create(path.join("nodes.tsv"))?);
        let mut edges = std::io::BufWriter::new(std::fs::File::create(path.join("edges.bin"))?);
        // HIDE=1: a test. The index counts nowhere, its answers are written as kind 5, to compare what the rules say without it.
        let hide = std::env::var("HIDE").is_ok();
        let mut near = Near::default();
        for (f, file) in self.tree.files.iter().enumerate() {
            let light = self.light(f);
            for (i, x) in file.items.iter().enumerate() {
                let p = (f as u32, i as u32);
                let status = match self.tree.status[f][i] { Status::Used => "used", Status::Named => "named", Status::Free => "free", Status::Unclear(w) => w };
                let kind = match x.command { Command::Theorem => "theorem", Command::Instance => "instance", Command::Context => "context", Command::Meta => "meta", Command::Example => "example", Command::Other(k) => k };
                let word: String = file.code[x.start..x.end].split_whitespace().next().unwrap_or("").chars().take(30).collect();
                let code = file.code[x.start..x.end].lines().filter(|l| !l.trim().is_empty()).count();
                writeln!(nodes, "{}\t{}\t{}\t{}\t{}\t{}\t{status}\t{kind}\t{}\t{}\t{}\t{}\t{word}\t{}\t{}\t{}", id(p), file.path, x.first_line, x.last_line, code, want.contains(&p) as u8, light as u8, self.proved.contains(&p) as u8, self.meant.has(p.0) as u8, x.names.join(" "), x.attributes.join(" ").replace(['\t', '\n'], " "), x.by_definition as u8, unseen(x))?;
                let head = crate::reasons::heading(&file.code[x.start..x.end]);
                let mut put = |q: Place, at: u32, how: u8, says: u8, silent: u8, more: (u8, Place)| -> Res {
                    for n in [id(p), id(q), at] { edges.write_all(&n.to_le_bytes())?; }
                    edges.write_all(&[how, says, silent, more.0])?;
                    Ok(edges.write_all(&(if more.1 == crate::reasons::ANY { u32::MAX } else if more.1 == crate::reasons::NEVER { u32::MAX - 1 } else { id(more.1) }).to_le_bytes())?)
                };
                for r in self.meant.within(p.0, x.start, x.end).filter(|r| r.2 != p && want.contains(&r.2)) { put(r.2, r.0, if hide { 5 } else { 1 }, 0, 0, (1 | ((r.0 as usize - x.start >= head.0 && r.0 as usize - x.start < head.1) as u8) << 2, crate::reasons::ANY))?; }
                for e in self.mentions.edges(p).iter().filter(|e| want.contains(&e.to)) {
                    let Some(named) = TESTS.count(e.says) else { continue };
                    if hide || self.meant.is(p.0, e.word, e.to).is_none() {
                        put(e.to, e.at, if named { 2 } else { 3 }, e.says.bits(), silent_why(self.tree, p, e.at as usize, e.to), (e.more, e.if_type))?;
                    }
                }
                let uses = self.mentions.uses[f][i];
                if uses > 0 {
                    for q in self.near(&mut near, p.0, want).iter().filter(|q| q.1 & uses as u32 > 0 && q.0 != p) { put(q.0, x.start as u32, 4, 0, 0, (0, crate::reasons::ANY))?; }
                }
            }
        }
        Ok(())
    }

    fn context(&self, p: Place) -> bool {
        self.tree.files[p.0 as usize].items[p.1 as usize].command == Command::Context
    }

    /// Every need of what stays for what goes. Empty: the plan is whole.
    pub fn check(&self, goes: &HashSet<Place>) -> Vec<(Place, Need)> {
        let mut near = Near::default();
        self.staying(goes).into_iter().flat_map(|p| self.needs(p, goes, &mut near)).collect()
    }

    /// Those of `want` that must stay.
    pub fn held(&self, want: &HashSet<Place>) -> HashMap<Place, Need> {
        let mut held: HashMap<Place, Need> = HashMap::new();
        let mut todo = self.staying(want);
        // What an attribute shows without a word stays; `stages` lets a `simp` theorem go with a type of its statement.
        let (mut sorted, mut near): (Vec<Place>, Near) = (want.iter().copied().collect(), Near::default());
        sorted.sort_unstable();   // so that two runs name the same reasons
        for p in sorted {
            let item = &self.tree.files[p.0 as usize].items[p.1 as usize];
            if unseen(item) > 0 {
                held.insert(p, Need { by: p, at: item.start as u32, how: "its attribute" });
                todo.push(p);
            }
        }
        // The lines of a file count from its first declaration that stays.
        let mut asleep: HashSet<u32> = (0..self.tree.files.len() as u32).collect();
        todo.iter().for_each(|p| _ = asleep.remove(&p.0));
        while let Some(p) = todo.pop() {
            if asleep.remove(&p.0) {
                todo.extend((0..self.tree.files[p.0 as usize].items.len() as u32).map(|i| (p.0, i)).filter(|q| self.context(*q)));
            }
            for (q, n) in self.needs(p, want, &mut near) {
                held.entry(q).or_insert_with(|| {
                    todo.push(q);
                    n
                });
            }
        }
        held
    }

    /// Tests the rule for local names (`bound`) where Lean's index says the truth: every place that means a declaration of the repository and that the rule
    /// calls a local name. Each line is a fault. And the number of places looked at.
    fn trial_local(&self) -> (String, usize) {
        let (mut out, mut seen) = (String::new(), 0);
        for (f, file) in self.tree.files.iter().enumerate() {
            let mut variables: Vec<Vec<&str>> = vec![vec![]];
            for (i, item) in file.items.iter().enumerate() {
                let (p, code) = ((f as u32, i as u32), &file.code[item.start..item.end]);
                let context = item.command == Command::Context;
                if context {
                    let n = scopes(code);
                    variables.extend((0..n).map(|_| vec![]));
                    variables.truncate((variables.len() as i32 + n.min(0)).max(1) as usize);
                    if code.trim_start().starts_with("variable") || code.trim_start().starts_with("universe") {
                        variables.last_mut().expect("the outermost stays").extend(arguments(code));
                    }
                }
                let mut locals = None;
                for r in self.meant.within(p.0, item.start, item.end).filter(|r| r.2 != p) {
                    let (at, word) = (r.0 as usize, &file.text[r.0 as usize..r.1 as usize]);
                    let target = &self.tree.files[r.2.0 as usize].items[r.2.1 as usize];
                    // A field or a constructor goes and stays with its type.
                    if item.command == Command::Meta || !target.names.iter().any(|n| last_part(n) == last_part(word)) || file.text[..at].ends_with('.') {
                        continue;
                    }
                    seen += 1;
                    let first = word.split('.').next().unwrap_or("");
                    let how = match () {
                        () if let Some(by) = locals.get_or_insert_with(|| bound(code)).by(first, at - item.start) => by.to_string(),
                        () if !context && held_by_variable(&variables, locals.as_ref().expect("just made"), code, at - item.start, first) => "variable".to_string(),
                        () => continue,
                    };
                    let (from, to) = (file.text[..at].rfind('\n').map_or(0, |k| k + 1), file.text[at..].find('\n').map_or(file.text.len(), |k| at + k));
                    writeln!(out, "{how}\t{}:{}\t{word}\t{}\t{}", file.path, file.text[..at].matches('\n').count() + 1, item.names.join(" "), file.text[from..to].trim()).expect("a string takes all");
                }
            }
        }
        (out, seen)
    }

    /// Tests `silent` where Lean's index says the truth: the places in used declarations that do mean an unused one. A line for each: whether `silent` sees it.
    fn trial(&self, want: &HashSet<Place>) -> String {
        let mut out = String::new();
        for (f, s) in self.tree.status.iter().enumerate() {
            for i in (0..s.len()).filter(|&i| self.proved.contains(&(f as u32, i as u32))) {
                let (file, p) = (&self.tree.files[f], (f as u32, i as u32));
                for r in self.meant.within(p.0, file.items[i].start, file.items[i].end).filter(|r| r.2 != p && want.contains(&r.2)) {
                    let at = r.0 as usize;
                    let (from, to) = (file.text[..at].rfind('\n').map_or(0, |k| k + 1), file.text[at..].find('\n').map_or(file.text.len(), |k| at + k));
                    writeln!(out, "{}\t{}:{}\t{}\t{}", if silent(self.tree, p, at, r.2) { "silent" } else { "MISSED" }, file.path, file.text[..at].matches('\n').count() + 1, &file.text[at..r.1 as usize], file.text[from..to].trim()).expect("a string takes all");
                }
            }
        }
        out
    }
}

/// `of` and all of `goes` that comes back with it.
#[cfg(test)]
pub fn with_needs(world: &World, of: Place, goes: &HashSet<Place>) -> HashSet<Place> {
    let (mut out, mut todo) = (HashSet::from([of]), vec![of]);
    while let Some(p) = todo.pop() {
        todo.extend(world.needs(p, goes, &mut Near::default()).into_iter().map(|x| x.0).filter(|q| out.insert(*q)));
    }
    out
}

fn status(list: &str) -> Status {
    match list {
        "unclear: example" if std::env::var("WEAK").is_ok() => Status::Free,
        s if s.starts_with("unclear") && s != "unclear: metaprogram" && std::env::var("WEAK").is_ok() => Status::Named,
        "used" => Status::Used,
        "unused, named in text" => Status::Named,
        s if s.starts_with("unused") => Status::Free,
        _ => Status::Unclear("in the list"),
    }
}

/// The files with what the list says of each declaration. It must be the list of this text.
fn tree(files: Vec<SourceFile>, list: &str) -> Res<Tree> {
    let mut said: HashMap<(&str, &str, &str), Status> = HashMap::new();
    for l in list.lines() {
        let w: Vec<&str> = l.splitn(8, '\t').collect();
        let [_, file, first, _, _, names, state, ..] = w[..] else { return Err(format!("the list: {l}").into()) };
        said.insert((file, first, names), status(state));
    }
    let mut all = vec![];
    for f in &files {
        let mut of = vec![];
        for i in &f.items {
            of.push(match i.command {
                Command::Context | Command::Meta => Status::Unclear("no declaration"),
                _ => *said.get(&(&f.path, &i.first_line.to_string(), &i.names.join(" "))).ok_or_else(|| format!("not in the list, which is of another text: {} {}", f.path, i.first_line))?,
            });
        }
        all.push(of);
    }
    Ok(Tree { files, status: all, block: vec![], blocks: vec![] })
}

/// The declarations whose text the older files do not have under the same names.
fn changed(files: &[SourceFile], old: &[SourceFile]) -> HashSet<Place> {
    let key = |f: &SourceFile, k: usize| {
        let mut h = std::hash::DefaultHasher::new();
        (f.items[k].names.join(" "), f.code[f.items[k].start..f.items[k].end].split_whitespace().collect::<Vec<_>>()).hash(&mut h);
        h.finish()
    };
    let before: HashSet<u64> = old.iter().flat_map(|x| (0..x.items.len()).map(move |k| key(x, k))).collect();
    let same = |f: usize, k: usize| before.contains(&key(&files[f], k));
    let all = files.iter().enumerate().flat_map(|(f, x)| (0..x.items.len()).filter(move |k| x.items[*k].command != Command::Context).map(move |k| (f, k)));
    all.filter(|&(f, k)| !same(f, k)).map(|(f, k)| (f as u32, k as u32)).collect()
}

/// Last parts of names that can stand before a dot because a term has that type.
fn types<'a>(files: &'a [SourceFile], library: &'a str) -> HashSet<&'a str> {
    let ours = files.iter().flat_map(|f| &f.items).filter(|i| matches!(i.command, Command::Other(_))).flat_map(|i| &i.names).map(|n| last_part(n));
    let theirs = library.lines().filter_map(|l| l.split_once('\t')).filter(|x| matches!(x.0, "inductive" | "def")).map(|x| last_part(x.1));
    ours.chain(theirs).chain(["Function"]).collect()
}

pub fn hold(repo: &str, revision: &str, list: &str, library: &str, want: &str, out: &Path, plan: Option<&str>) -> Res {
    let mut files = sources(repo, revision)?;
    files.retain(|f| f.path != "Challenge.lean");
    let (list, library, want) = (std::fs::read_to_string(list)?, std::fs::read_to_string(library)?, std::fs::read_to_string(want)?);
    let tree = tree(files, &list)?;
    let sees = Sees::new(&tree.files)?;
    let (names, _) = Names::read(&tree.files);
    // NAMED=facts.tsv: the table of the terms, with `cited` beside it; what used declarations cite explains the names in their text.
    let facts_path = std::env::var("NAMED").ok();
    let facts_text = facts_path.as_ref().map(std::fs::read_to_string).transpose()?;
    let facts = facts_text.iter().flat_map(|t| t.lines().skip(1)).map(|l| fact(l).ok_or_else(|| format!("facts: {l}"))).collect::<Result<Vec<_>, _>>()?;
    // The terms are of the revision `original`. A declaration whose text is another one now (a merge, a citation) has no term here: its words all count.
    let (changed, cites) = std::thread::scope(|scope| {
        let changed = scope.spawn(|| match facts_path { Some(_) => sources(repo, "original").map(|old| changed(&tree.files, &old)).map_err(|e| e.to_string()), None => Ok(HashSet::new()) });
        let cites = match &facts_path { Some(p) => cited(Path::new(p), &facts, &names), None => Ok(Cited { names: vec![], of: HashMap::new() }) };
        (changed.join().expect("the comparison does not panic"), cites)
    });
    let (changed, mut cites): (HashSet<Place>, Cited) = (changed?, cites?);
    cites.of.retain(|p, _| !changed.contains(p));
    let named = facts_path.is_some();
    // INDEX=table: files and their `.ilean`.
    let meant = std::env::var("INDEX").map_or(Ok(Meant::default()), |t| Meant::read(&tree.files, &names, &t))?;
    let mut theirs: HashSet<&str> = library.lines().filter_map(|l| l.split_once('\t')).filter(|x| matches!(x.0, "inductive" | "def")).map(|x| last_part(x.1)).collect();
    theirs.insert("Function");
    let mentions = Mentions::read(&tree, &sees, &types(&tree.files, &library), &cites, named, THREADS, &theirs);
    drop(cites);
    let twins: HashSet<Place> = names.twins.values().filter(|t| t.iter().any(|p| tree.status[p.0 as usize][p.1 as usize] == Status::Used)).flatten().copied().collect();
    let proved = facts.iter().filter_map(|f| names.owner(f.name)).filter(|o| o.1 && !twins.contains(&o.0) && !changed.contains(&o.0)).map(|o| o.0).collect();
    println!("declarations with another text than in the export: {}", changed.len());
    let world = World { tree: &tree, sees: &sees, mentions: &mentions, meant: &meant, named, terms: std::env::var("TERMS").is_ok_and(|v| v == "1"), proved };
    std::fs::create_dir_all(out)?;
    let item = |p: Place| &tree.files[p.0 as usize].items[p.1 as usize];
    let show = |p: Place| format!("{}\t{}", tree.files[p.0 as usize].path, if item(p).names.is_empty() { format!("line {}", item(p).first_line) } else { item(p).names.join(" ") });
    let line = |n: &Need| tree.files[n.by.0 as usize].text[..n.at as usize].matches('\n').count() + 1;
    let why = |n: &Need| format!("{}\t{}\t{}", n.how, show(n.by), line(n));
    let lines = |p: Place| item(p).last_line - item(p).first_line + 1;
    let of_list = |text: &str| -> HashSet<Place> {
        let rows: HashSet<(&str, &str)> = text.lines().filter_map(|l| { let mut w = l.split('\t'); Some((w.next()?, w.next()?)) }).collect();
        let below: Vec<&str> = text.lines().filter(|l| !l.contains('\t') && !l.trim().is_empty()).map(|l| l.trim_end_matches('/')).collect();
        let mut out = HashSet::new();
        for (f, file) in tree.files.iter().enumerate() {
            let whole = below.iter().any(|b| file.path.strip_prefix(b).is_some_and(|r| r.is_empty() || r.starts_with('/')));
            out.extend(file.items.iter().enumerate().filter(|(i, x)| (tree.status[f][*i] == Status::Free || named && tree.status[f][*i] == Status::Named) && !twins.contains(&(f as u32, *i as u32)) && (whole || rows.contains(&(&file.path, &x.names.join(" "))))).map(|(i, _)| (f as u32, i as u32)));
        }
        out
    };
    let sum = |of: &mut dyn Iterator<Item = Place>| of.fold((0, 0), |s, p| (s.0 + 1, s.1 + lines(p)));
    if let Some(plan) = plan {
        let text = std::fs::read_to_string(plan)?;
        let goes = of_list(&text);
        if goes.len() != text.lines().count() {
            println!("the plan has {} rows, {} of them are free declarations of this text", text.lines().count(), goes.len());
        }
        let found = world.check(&goes);
        let mut rows = BTreeMap::new();
        found.iter().for_each(|(q, n)| _ = rows.entry((show(*q), show(n.by))).or_insert_with(|| format!("{}\t{}\n", show(*q), why(n))));
        std::fs::write(out.join("check.tsv"), rows.into_values().collect::<String>())?;
        println!("check: {} that go are needed by {} that stay", found.iter().map(|x| x.0).collect::<HashSet<_>>().len(), found.iter().map(|x| x.1.by).collect::<HashSet<_>>().len());
        write_needs(&world, &goes, &show, &out.join("plan.needs.tsv"))?;
    }
    let mut want = of_list(&want);
    if let Ok(path) = std::env::var("HOLD") {
        let kept = kept(&tree.files, &std::fs::read_to_string(&path)?)?;
        let before = want.len();
        want.retain(|p| !kept.contains(p));
        println!("held by {path}: {} of {} that the list lets go", before - want.len(), before);
    }
    // Three readers of the same tables; none waits for another one.
    let held = std::thread::scope(|scope| -> Res<HashMap<Place, Need>> {
        let trial = scope.spawn(|| (std::env::var("INDEX").is_ok() && named).then(|| (world.trial(&want), world.trial_local())));
        let dump = scope.spawn(|| std::env::var("DUMP").map_or(Ok(()), |path| world.dump(&want, Path::new(&path)).map_err(|e| e.to_string())));
        let held = world.held(&want);
        if let Some((text, (faults, seen))) = trial.join().expect("the trial does not panic") {
            std::fs::write(out.join("trial.tsv"), text)?;
            std::fs::write(out.join("trial-local.tsv"), &faults)?;
            println!("names that mean a declaration, by the index: {seen}; called local by mistake: {}", faults.lines().count());
        }
        dump.join().expect("the dump does not panic")?;
        Ok(held)
    })?;
    let (mut only, mut no) = (vec![], vec![]);
    want.iter().for_each(|p| match held.get(p) { None => only.push(format!("{}\n", show(*p))), Some(n) => no.push(format!("{}\t{}\n", show(*p), why(n))) });
    only.sort_unstable();
    no.sort_unstable();
    std::fs::write(out.join("only.tsv"), only.concat())?;
    std::fs::write(out.join("held.tsv"), no.concat())?;
    let goes: HashSet<Place> = want.iter().copied().filter(|p| !held.contains_key(p)).collect();
    println!("goes: {:?} declarations and lines; held: {:?}; needs of what stays for what goes: {}", sum(&mut goes.iter().copied()), sum(&mut held.keys().copied()), world.check(&goes).len());
    if world.terms {
        std::fs::write(out.join("dismissed.tsv"), world.dismissed(&goes))?;
    }
    write_needs(&world, &goes, &show, &out.join("needs.tsv"))
}

/// HOLD=file: what stays although the list lets it go, with all it needs: FILE, NAME (`*`: all of the file) and a reason. A line that fits nothing is a fault:
/// it was meant to hold something.
fn kept(files: &[SourceFile], text: &str) -> Res<HashSet<Place>> {
    let mut out = HashSet::new();
    for l in text.lines().filter(|l| !l.trim().is_empty() && !l.starts_with('#')) {
        let [path, name, reason] = l.splitn(3, '\t').collect::<Vec<_>>()[..] else { return Err(format!("HOLD: not FILE, NAME, REASON: {l}").into()) };
        let f = files.iter().position(|f| f.path == path).ok_or_else(|| format!("HOLD: no such file: {path}"))?;
        let before = out.len();
        out.extend(files[f].items.iter().enumerate().filter(|(_, i)| name == "*" || i.names.join(" ") == name).map(|(i, _)| (f as u32, i as u32)));
        if reason.trim().is_empty() || out.len() == before && !files[f].items.iter().any(|i| name == "*" || i.names.join(" ") == name) {
            return Err(format!("HOLD: no reason, or nothing has this name: {l}").into());
        }
    }
    Ok(out)
}

/// What comes back with each one: FILE, NAME, FILE, NAME.
fn write_needs(world: &World, goes: &HashSet<Place>, show: &dyn Fn(Place) -> String, path: &Path) -> Res {
    let mut out = String::new();
    let (mut sorted, mut near): (Vec<Place>, Near) = (goes.iter().copied().collect(), Near::default());
    sorted.sort_unstable();
    for p in sorted {
        let of: std::collections::BTreeSet<Place> = world.needs(p, goes, &mut near).into_iter().map(|x| x.0).collect();
        for q in of {
            writeln!(out, "{}\t{}", show(p), show(q))?;
        }
    }
    Ok(std::fs::write(path, out)?)
}

/// Whether this place of a proved declaration can need `to` though the finished term does not have it. Lean unfolds definitions, so only a theorem can be
/// ruled out; and that not inside a list `[..]`, nor below or on a line with a tactic that opens names or may fail, or with a step whose value or type
/// Lean may drop (`have` that nothing uses, `show`), or with an elaborator that reads a term and keeps only part of it: `type_of% foo` leaves the type,
/// and so may every word that ends with `%`. Anywhere else the term would have it, and it has not.
fn silent(tree: &Tree, by: Place, at: usize, to: Place) -> bool {
    silent_why(tree, by, at, to) > 0
}

/// 0: ruled out; 1: no theorem; 2: in `[..]`; 3: a word of `WORDS` on or above the line; 4: in a default.
fn silent_why(tree: &Tree, by: Place, at: usize, to: Place) -> u8 {
    const WORDS: [&str; 34] = ["<|>", "replace", "specialize", "rcases", "generalize", "conv", "unfold", "delta", "first", "try", "<;>", "|", "grind", "aesop", "norm_num", "attribute", "in", "open", "any_goals", "have", "haveI", "let", "letI", "show", "change", "set",
        "suffices", "inferInstanceAs", "obtain", "convert", "rfl", "by_cases", "repeat", "all_goals"];
    let file = &tree.files[by.0 as usize];
    let item = &file.items[by.1 as usize];
    if tree.files[to.0 as usize].items[to.1 as usize].command != Command::Theorem {
        return 1;
    }
    let before = &file.code[item.start..at];
    if before.chars().fold(0i32, |k, c| match c { '[' => k + 1, ']' => (k - 1).max(0), _ => k }) > 0 {
        return 2;
    }
    let opens = |l: &str| l.split(|c: char| c.is_whitespace() || "()[]{},·⟨⟩".contains(c)).any(|w| WORDS.contains(&w) || w.contains("simp") || w.len() > 1 && w.ends_with('%'));
    // The tactic or term of a default (`(h : p := by foo)`, `field : p := by foo`) is kept as text: the term names only what it is told to run.
    let mut open = vec![false];
    for (k, c) in before.char_indices() {
        match c { '(' | '{' | '[' | '⟨' => open.push(false), ')' | '}' | ']' | '⟩' => { if open.len() > 1 { open.pop(); } } ':' if before[k..].starts_with(":=") => *open.last_mut().expect("the outermost stays") = true, _ => {} }
    }
    if open[1..].contains(&true) || matches!(item.command, Command::Other("structure" | "class" | "inductive")) && open[0] || matches!(item.command, Command::Other("structure" | "class")) && before.contains(":=") {
        return 4;
    }
    let to_end = file.code[at..].find('\n').map_or(file.code.len(), |k| at + k);
    // Its own line, then each line above that is further left than all below it.
    let mut left = usize::MAX;
    let found = file.code[item.start..to_end].lines().rev().filter(|l| !l.trim().is_empty()).any(|l| {
        let indent = l.len() - l.trim_start().len();
        let above = indent < left;
        left = left.min(indent);
        above && opens(l)
    });
    if found { 3 } else { 0 }
}

#[cfg(test)]
mod named_tests {
    use super::*;
    use crate::source::read;

    /// A theorem `foo` and a used `t` with this text; whether the place of `foo` in `t` can need it.
    fn sees(kind: &str, text: &str) -> bool {
        let file = read("A.lean", format!("{kind} foo : p := h\n{text}\n"));
        let at = file.text.rfind("foo").unwrap();
        let tree = Tree { files: vec![file], status: vec![vec![Status::Named, Status::Used]], block: vec![], blocks: vec![] };
        silent(&tree, (0, 1), at, (0, 0))
    }

    #[test]
    fn what_a_term_may_not_show() {
        for held in ["theorem t : q := by\n  simp [a,\n    foo]", "theorem t : q := by\n  first\n    | exact foo\n    | rfl", "theorem t : q := by\n  have := foo\n  exact g", "theorem t : q := by\n  have : p :=\n    foo\n  exact g",
            "theorem t : q := by\n  simpa using foo", "theorem t : q := by rw [foo]", "theorem t : q := by\n  haveI := foo; exact g",
            "theorem t : type_of% (@_root_.foo _) := @g", "theorem t : type_of%\n    (foo _) := g", "theorem t : q := fast% foo",
            "theorem t : q := by\n  replace h := foo\n  exact g", "theorem t : q := by\n  exact foo <|> exact g",
            "theorem t (h : p := by exact h.foo) : q := g", "theorem t\n    (h : p := by\n      exact h.foo) : q := g", "structure T where\n  a : N\n  h : p := by exact a.foo"] {
            assert!(sees("theorem", held), "{held}");
        }
        for free in ["theorem t : q := h.foo", "theorem t : a % foo = 0 := g", "theorem t : q := by\n  simp\n  exact h.foo", "theorem t : q := by\n  have := a\n  exact foo"] {
            assert!(!sees("theorem", free), "{free}");
        }
        assert!(sees("def", "theorem t : q := h.foo"), "Lean unfolds definitions");
    }

    #[test]
    fn found_without_its_name() {
        let of = |t: &str| unseen(&read("A.lean", format!("{t}\n")).items[0]);
        for (text, want) in [("theorem s : p := a", 0), ("@[simp] theorem s : p := a", 1), ("@[simp high, deprecated a (since := \"b\")] theorem s : p := a", 1), ("@[scoped simp 900] theorem s : p := a", 1),
            ("@[fun_prop] theorem s : p := a", 2), ("@[simp, fun_prop] theorem s : p := a", 2), ("@[local gcongr] theorem s : p := a", 2), ("@[ext] theorem s : p := a", 2), ("@[ext] structure S where\n  a : N", 0),
            ("@[elab_as_elim] theorem s : p := a", 0), ("@[induction_eliminator] theorem s : p := a", 2), ("@[to_additive (attr := simp)] theorem s : p := a", 2), ("@[my_new_set] theorem s : p := a", 2),
            ("@[norm_cast] theorem s : p := a", 2), ("@[grind =] theorem s : p := a", 2), ("@[reducible] def s : p := a", 0), ("@[simps!] def s : p := a", 2)] {
            assert_eq!(of(text), want, "{text}");
        }
    }

    #[test]
    fn a_list_of_what_stays() {
        let files = [read("A.lean", "theorem s : p := a\ntheorem t : q := b\n".into()), read("B.lean", "theorem s : p := a\n".into())];
        let of = |t: &str| kept(&files, t).map(|k| { let mut k: Vec<_> = k.into_iter().collect(); k.sort_unstable(); k }).map_err(|e| e.to_string());
        assert_eq!(of("# why\nA.lean\tt\todd\n"), Ok(vec![(0, 1)]));
        assert_eq!(of("A.lean\t*\todd\nA.lean\tt\todd\n"), Ok(vec![(0, 0), (0, 1)]));
        for fault in ["A.lean\tu\todd", "C.lean\t*\todd", "A.lean\tt", "A.lean\tt\t "] {
            assert!(of(fault).is_err(), "{fault}");
        }
    }

    #[test]
    fn a_new_text_has_no_old_term() {
        let old = [read("A.lean", "theorem s : p := a\ntheorem t : q := b\n".into())];
        let new = [read("B.lean", "theorem s : p :=\n  a\ntheorem t : q := foo\n".into())];
        assert_eq!(changed(&new, &old), HashSet::from([(0, 1)]));
    }

    /// `held` as a whole: files `A`, `B`, .., each sees those before it; a declaration named `..foo` is unused, every other one used and proved by its own term.
    fn stays(texts: &[&str], index: &[(usize, String)]) -> Vec<String> {
        let module = |k: usize| ["A", "B", "C", "D"][k];
        let import = |k: usize| (0..k).filter(|n| k > 1 || !texts[k].contains(texts[*n])).map(|n| format!("import {}\n", module(n))).collect::<String>();
        let files: Vec<SourceFile> = texts.iter().enumerate().map(|(k, t)| read(&format!("{}.lean", module(k)), import(k) + t)).collect();
        let is_foo = |i: &crate::source::Item| i.names.iter().any(|n| last_part(n) == "foo");
        let status = files.iter().map(|f| f.items.iter().map(|i| match i.command { Command::Context | Command::Meta => Status::Unclear("no declaration"), _ if is_foo(i) => Status::Named, _ => Status::Used }).collect()).collect();
        let (sees, tree) = (Sees::new(&files).unwrap(), Tree { files, status, block: vec![], blocks: vec![] });
        let (names, _) = Names::read(&tree.files);
        let dir = std::env::temp_dir().join(format!("export-stays-{}-{:?}", std::process::id(), std::thread::current().id()));
        std::fs::create_dir_all(&dir).unwrap();
        let mut table = String::new();
        for (k, references) in index {
            let at = dir.join(format!("{}.ilean", module(*k)));
            std::fs::write(&at, format!(r#"{{"module":"{}","references":{{{references}}}}}"#, module(*k))).unwrap();
            writeln!(table, "{}.lean\t{}", module(*k), at.display()).unwrap();
        }
        std::fs::write(dir.join("table"), table).unwrap();
        let meant = Meant::read(&tree.files, &names, dir.join("table").to_str().unwrap()).unwrap();
        std::fs::remove_dir_all(&dir).unwrap();
        let mentions = Mentions::read(&tree, &sees, &HashSet::from(["S"]), &Cited { names: vec![], of: HashMap::new() }, true, 1, &HashSet::new());
        let all = || tree.files.iter().enumerate().flat_map(|(f, x)| (0..x.items.len()).map(move |i| (f as u32, i as u32)));
        let foo = |p: &Place| is_foo(&tree.files[p.0 as usize].items[p.1 as usize]);
        let (want, proved) = (all().filter(foo).collect(), all().filter(|p| !foo(p) && tree.files[p.0 as usize].items[p.1 as usize].command == Command::Theorem).collect());
        let world = World { tree: &tree, sees: &sees, mentions: &mentions, meant: &meant, named: true, terms: true, proved };
        let held = world.held(&want);
        let goes: HashSet<Place> = want.iter().copied().filter(|p| !held.contains_key(p)).collect();
        assert_eq!(world.check(&goes).len(), 0, "the plan is whole");

        let mut out: Vec<String> = held.keys().map(|p| format!("{}:{}", module(p.0 as usize), tree.files[p.0 as usize].items[p.1 as usize].names[0])).collect();
        out.sort_unstable();
        out
    }

    #[test]
    fn lines_of_a_file_that_goes() {
        let a = "namespace S\ntheorem foo : p := h\nend S\n";
        // Nothing but its lines would stay in B, so they hold nothing.
        for line in ["open S (foo)", "variable (h : q S.foo)", "open S\nvariable (h : q foo)\ninclude h"] {
            assert_eq!(stays(&[a, &format!("{line}\ntheorem U.foo : q := h")], &[]), [""; 0], "{line}");
            // One used declaration in B: they hold.
            assert_eq!(stays(&[a, &format!("{line}\ntheorem U.foo : q := h\ntheorem t : r := g")], &[]), ["A:S.foo"], "{line}");
            // One that is itself held wakes them.
            assert_eq!(stays(&[a, &format!("{line}\ntheorem U.foo : q := h"), "theorem t : r := by simp [U.foo]"], &[]), ["A:S.foo", "B:U.foo"], "{line}");
        }
        // A line that does something stays, whatever else goes.
        for line in ["attribute [simp] S.foo", "notation \"n\" => S.foo"] {
            assert_eq!(stays(&[a, &format!("{line}\ntheorem U.foo : q := h")], &[]), ["A:S.foo"], "{line}");
        }
    }

    #[test]
    fn one_name_in_two_files() {
        let (foo, user) = ("theorem S.foo : p := h\n", "theorem t : q := by simp [S.foo]");
        // No index: both stay, whichever the list knows.
        assert_eq!(stays(&[foo, foo, user], &[]), ["A:S.foo", "B:S.foo"]);
        let means = |module: &str| format!(r#""{{\"c\":{{\"m\":\"{module}\",\"n\":\"S.foo\"}}}}":{{"definition":null,"usages":[[2,27,2,32,"t"]]}}"#);
        assert_eq!(stays(&[foo, foo, user], &[(2, means("A"))]), ["A:S.foo"]);
        assert_eq!(stays(&[foo, foo, user], &[(2, means("B"))]), ["B:S.foo"]);
        // The index is from a time when another file had it: no answer, so the words count.
        assert_eq!(stays(&[foo, foo, user], &[(2, means("Z"))]), ["A:S.foo", "B:S.foo"]);
        assert_eq!(stays(&["theorem U.foo : p := h\n", "open U\n", "theorem t : q := by simp [U.foo]"], &[(2, means("B").replace("S.foo", "S.old"))]), ["A:U.foo"]);
    }

    #[test]
    fn an_index_decides() {
        let file = read("A.lean", "theorem N.foo : p := h\ntheorem t : q := ⟨x.foo, y.foo⟩\n".into());
        let files = [file];
        let (names, _) = crate::compare::Names::read(&files);
        let dir = std::env::temp_dir().join("export-index-test");
        std::fs::create_dir_all(&dir).unwrap();
        let place = |n: &str, r: &str| format!(r#""{{\"c\":{{\"m\":\"A\",\"n\":\"{n}\"}}}}":{{"definition":null,"usages":[{r}]}}"#);
        std::fs::write(dir.join("A.ilean"), format!(r#"{{"module":"A","references":{{{},{}}}}}"#, place("N.foo", "[1,20,1,23,\"t\"]"), place("M.foo", "[1,27,1,30,\"t\"]").replace(r#"\"m\":\"A\""#, r#"\"m\":\"Library\""#))).unwrap();
        std::fs::write(dir.join("table"), format!("A.lean\t{}\n", dir.join("A.ilean").display())).unwrap();
        let meant = Meant::read(&files, &names, dir.join("table").to_str().unwrap()).unwrap();
        let word = |k: usize| { let at = files[0].text.match_indices("foo").nth(k).unwrap().0 as u32; meant.is(0, (at, at + 3), (0, 0)) };
        assert_eq!((word(0), word(1), word(2)), (None, Some(true), Some(false)));
    }
}
