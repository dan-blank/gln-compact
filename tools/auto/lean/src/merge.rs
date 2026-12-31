//! Kind `dedup`: of the declarations that are the same (Same.lean) one stays, and the others go. The name that stays is written at every
//! place that named another one, or one `open NS (t)` stands where the copy stood. What the text does not settle is left alone.
use crate::{
    blocks::{Block, Blocks, Keep, Word},
    direct::{Held, word_place},
    text::*,
    tree::{Direct, Fact, Group, Tree},
};
use auto_general::{
    Res,
    edit::{Edit, Place},
    rounds::Run,
};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

/// What a merge asks of other files as long as it is active; worked out when the text is written, since a user can be deleted itself.
#[derive(Serialize, Deserialize, Default)]
pub struct Merge {
    /// Of the declaration that stays: the module to import where a user stands.
    pub module: String,
    /// The users: file, first byte.
    pub users: Vec<(String, usize)>,
    /// Places that are written short, and so need an `open` line.
    pub short: Vec<Short>,
    /// Further imports, where a new text names something else (ahead.rs): file, first byte, module.
    #[serde(default)]
    pub more: Vec<(String, usize, String)>,
}

#[derive(Serialize, Deserialize, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Short {
    pub file: String,
    pub place: usize,
    /// Above the declaration with the place; until where a line there is in force; the line.
    pub at: usize,
    pub until: usize,
    pub line: String,
}

/// Attributes that a line `attribute [local ..]` can give.
const HERE: [&str; 4] = ["simp", "instance", "ext", "gcongr"];

/// The names in the brackets in front of the colon of a statement, and what stands behind that colon.
pub fn binders(head: &str) -> (BTreeSet<&str>, &str) {
    let (mut depth, mut from, mut out) = (0, None, BTreeSet::new());
    for (i, c) in head.char_indices() {
        match c {
            '(' | '{' | '⦃' | '[' | '⟨' => {
                depth += 1;
                if depth == 1 {
                    from = Some(i + c.len_utf8());
                }
            }
            ')' | '}' | '⦄' | ']' | '⟩' => {
                depth -= 1;
                if depth == 0 {
                    from = None;
                }
            }
            ':' if depth == 0 => return (out, &head[i + 1..]),
            ':' if depth == 1 => {
                if let Some(names) = from.take() {
                    out.extend(head[names..i].split_whitespace());
                }
            }
            _ => {}
        }
    }
    (out, "")
}

/// Where the proof of a theorem begins behind its statement: at `:=` (those of a `let` or `have` in the statement do not count), at `where`,
/// or at the first line `| a, b => ..`.
pub fn proof_start(code: &str) -> Option<usize> {
    let (mut depth, mut lets, mut word) = (0i32, 0, 0);
    for (i, c) in code.char_indices() {
        let first = || code[..i].rsplit('\n').next().is_some_and(|l| l.trim().is_empty());
        if depth == 0 && lets == 0 && c == '|' && code[i..].starts_with("| ") && first() && code[i..].split("\n\n").next().is_some_and(|x| x.contains("=>")) {
            return Some(i);
        }
        match c {
            '(' | '[' | '{' | '⟨' | '⦃' => depth += 1,
            ')' | ']' | '}' | '⟩' | '⦄' => depth -= 1,
            ':' if depth == 0 && code[i..].starts_with(":=") => {
                if lets == 0 {
                    return Some(i);
                }
                lets -= 1;
            }
            _ => {}
        }
        if is_word(c) {
            continue;
        }
        if depth == 0 && &code[word..i] == "where" {
            return Some(word);
        }
        lets += (depth == 0 && matches!(&code[word..i], "let" | "have" | "letI" | "haveI")) as i32;
        word = i + c.len_utf8();
    }
    None
}

/// A name longer than this is never written out at a place that had a short one.
const LONG: usize = 60;

/// File -> modules that its text needs for the active merges. Also puts the `open` lines above the first declaration that needs one.
pub fn link(merges: &BTreeMap<String, Merge>, run: &mut Run, without: &[usize]) -> BTreeMap<String, BTreeSet<String>> {
    let (mut out, mut gone) = (BTreeMap::<String, BTreeSet<String>>::new(), HashMap::<String, BTreeMap<usize, usize>>::new());
    let active = run.active(without);
    active.iter().for_each(|&i| _ = gone.entry(run.edits[i].file.clone()).or_default().insert(run.edits[i].start, run.edits[i].end));
    let stays = |f: &str, at: usize| gone.get(f).and_then(|g| g.range(..=at).next_back()).is_none_or(|x| *x.1 <= at);
    let mut short = vec![];
    for i in active {
        let e = &mut run.edits[i];
        let Some(m) = merges.get(&e.label()) else { continue };
        e.also.retain(|p| p.start < p.end || !p.put.ends_with('\n')); // the `open` lines of last time
        short.extend(m.short.iter().filter(|s| stays(&s.file, s.place)).map(|s| (s, i)));
        for u in m.users.iter().filter(|u| stays(&u.0, u.1)) {
            out.entry(u.0.clone()).or_default().insert(m.module.clone());
        }
        // in the new text of the edit itself nothing is gone
        for (file, _, module) in m.more.iter().filter(|u| stays(&u.0, u.1) || u.0 == e.file && (e.start..e.end).contains(&u.1)) {
            out.entry(file.clone()).or_default().insert(module.clone());
        }
    }
    short.sort();
    let mut open = HashMap::<(&str, &str), usize>::new();
    for (s, i) in short {
        let until = open.entry((&s.file, &s.line)).or_default();
        if *until <= s.place {
            *until = s.until;
            run.edits[i].also.push(Place { file: s.file.clone(), start: s.at, end: s.at, put: s.line.clone() });
        }
    }
    out
}

/// Those of `asked` that `module` does not see in the untouched text (`imports`), without what comes with another one of them. An import that only
/// another file gets does not count: that file can fail, and this one would then fail with it.
pub fn missing(imports: &BTreeMap<String, Vec<String>>, module: &str, asked: BTreeSet<String>) -> Vec<String> {
    let above = |m: &str| {
        let (mut seen, mut todo) = (BTreeSet::<&str>::new(), vec![m.to_string()]);
        while let Some(m) = todo.pop() {
            todo.extend(imports.get(&m).into_iter().flatten().filter(|i| seen.insert(i)).cloned());
        }
        seen
    };
    let seen = above(module);
    let new: Vec<String> = asked.into_iter().filter(|m| m != module && !seen.contains(m.as_str())).collect();
    let mut brought = BTreeSet::new();
    new.iter().for_each(|m| brought.extend(above(m)));
    new.iter().filter(|m| !brought.contains(m.as_str())).cloned().collect()
}

/// New imports go below the last one, in its style; and how many lines came in.
pub fn with_imports(text: &str, new: &[String]) -> (String, usize) {
    let code = blank(text);
    let last = code.split_inclusive('\n').scan(0, |at, l| Some((std::mem::replace(at, *at + l.len()), l))).filter(|x| starts_with_word(x.1.trim_start_matches("public "), &["import"])).last();
    let (at, style) = last.map_or((0, ""), |(at, l)| (at + l.len(), if l.starts_with("public ") { "public " } else { "" }));
    (text[..at].to_string() + &new.iter().map(|m| format!("{style}import {m}\n")).collect::<String>() + &text[at..], new.len())
}

/// `open NS (a)` above `open NS (b)` is one line; blank lines between `open NS (..)` lines go.
pub fn one_open(text: &str) -> String {
    let parts = |l: &str| l.strip_prefix("open ").and_then(|r| r.trim_end().strip_suffix(')')).and_then(|r| r.split_once(" (")).map(|(a, b)| (a.to_string(), b.to_string()));
    let mut out: Vec<String> = vec![];
    for l in text.split_inclusive('\n') {
        if let Some((ns, names)) = parts(l) {
            let above = out.iter().rposition(|o| !o.trim().is_empty()).and_then(|k| Some((k, parts(&out[k])?)));
            if let Some((k, up)) = above {
                out.truncate(k + 1);
                if up.0 == ns {
                    let new = names.split(' ').filter(|n| !up.1.split(' ').any(|u| u == *n)).map(|n| format!(" {n}")).collect::<String>();
                    out[k] = format!("open {ns} ({}{new})\n", up.1);
                    continue;
                }
            }
        }
        out.push(l.into());
    }
    out.concat()
}

/// Which module sees which, with the imports that merges would add. So no circle can arise.
pub struct Sees {
    pub index: HashMap<String, usize>,
    rows: Vec<Vec<u64>>,
}

impl Sees {
    pub fn read(tree: &Tree) -> Res<Sees> {
        let imports = tree.imports()?;
        let index: HashMap<String, usize> = imports.keys().enumerate().map(|(i, m)| (m.clone(), i)).collect();
        let mut sees = Sees { rows: vec![vec![0; index.len() / 64 + 1]; index.len()], index };
        for (m, q) in &imports {
            q.iter().for_each(|i| sees.add(sees.index[m], sees.index[i]));
        }
        Ok(sees)
    }

    pub fn has(&self, a: usize, b: usize) -> bool {
        a == b || self.rows[a][b / 64] >> (b % 64) & 1 == 1
    }

    pub fn add(&mut self, a: usize, b: usize) {
        if self.has(a, b) {
            return;
        }
        let mut new = self.rows[b].clone();
        new[b / 64] |= 1 << (b % 64);
        for i in 0..self.rows.len() {
            if self.has(i, a) {
                self.rows[i].iter_mut().zip(&new).for_each(|(x, y)| *x |= y);
            }
        }
    }

    pub fn size(&self, a: usize) -> u32 {
        self.rows[a].iter().map(|w| w.count_ones()).sum()
    }
}

/// How `cover` writes a call: the term of Cover.lean, and which arguments of the special theorem a call writes.
pub struct Call {
    pub term: String,
    pub explicit: Vec<usize>,
}

/// By so many characters the arguments of one call may grow.
const GROW: usize = 20;

impl Call {
    fn places(&self, file: &str, code: &str, name: (usize, usize)) -> Why<Vec<Place>> {
        let new = crate::calls::call(code, name, &self.term, &self.explicit)?;
        if new.iter().map(|n| n.2.chars().count()).sum::<usize>() > new.iter().map(|n| code[n.0..n.1].chars().count()).sum::<usize>() + GROW {
            return Err("a call would get longer".into());
        }
        Ok(new.into_iter().map(|(start, end, put)| Place { file: file.into(), start, end, put }).collect())
    }
}

pub struct Find<'a> {
    pub all: &'a [Block],
    /// Block -> its only name with a place, as Lean knows it.
    pub name: HashMap<usize, &'a str>,
    /// Block -> the ends of the further names that its attributes make: `_assoc`.
    pub more: HashMap<usize, Vec<&'a str>>,
    /// Name -> the first one that is the same.
    pub first: HashMap<&'a str, &'a str>,
    /// Names that several blocks have in their files.
    pub holders: HashMap<&'a str, Vec<usize>>,
    /// Those that lose their `private`.
    pub freed: BTreeSet<usize>,
    /// The group in work.
    pub peers: BTreeSet<usize>,
    /// Last part of a name -> the names (public) and their modules; none: a library.
    pub lasts: HashMap<&'a str, BTreeSet<(&'a str, Option<usize>)>>,
    /// File -> the namespaces that it opens or is in.
    pub spaces: HashMap<&'a str, BTreeSet<String>>,
    pub fact: HashMap<&'a str, &'a Fact>,
    pub texts: BTreeMap<&'a str, (String, String)>,
    pub users: HashMap<usize, BTreeSet<usize>>,
    pub exports: HashMap<usize, Vec<Place>>,
    pub aliased: BTreeSet<usize>,
    pub leave: HashSet<String>,
    /// Block that goes -> the one that stays.
    pub into: HashMap<usize, usize>,
    /// Of the merge found last: what had to be merged before: the type of `h.foo`, the definitions that the two are about.
    pub through: BTreeSet<usize>,
    /// A wrapper -> the declaration with its proof, which takes its name.
    pub proof: HashMap<usize, usize>,
    /// File -> its module.
    pub files: HashMap<String, String>,
    pub sees: Sees,
    /// As it was before the merges.
    pub sees_first: Sees,
    /// Definition that stays -> why.
    pub left: HashMap<usize, String>,
    /// Names that a declaration has here and in another file, one of them private.
    pub twice: BTreeSet<&'a str>,
    /// Names without a dot that the compiled terms use: written short, another one with this ending is ambiguous.
    pub root: BTreeSet<&'a str>,
    /// Name -> its block.
    pub owner: HashMap<&'a str, usize>,
    /// With a table: block -> what became equal below for it to be equal; there `about` need not guess from what the two cite.
    pub rests: Option<HashMap<usize, Vec<Rest>>>,
}

/// A constant that a declaration cites, and the equal one that the declaration cites which should stay; with their blocks, if in the tree.
pub type Rest = ((String, Option<usize>), (String, Option<usize>));

pub type Why<T> = Result<T, String>;

impl<'a> Find<'a> {
    /// `same`: the groups of Same.lean; a kind that does not ask for them gives none.
    pub fn read(tree: &Tree, blocks: &'a Blocks, facts: &'a BTreeMap<String, Vec<Fact>>, same: &'a HashMap<String, Group>) -> Res<Find<'a>> {
        let all = &blocks.all;
        let fact: HashMap<&str, &Fact> = facts.values().flatten().map(|f| (f.n.as_str(), f)).collect();
        let mut texts = BTreeMap::new();
        for file in all.iter().map(|b| b.file.as_str()).filter(|f| !f.is_empty()).collect::<BTreeSet<_>>() {
            let text = tree.read(file)?;
            let code = blank(&text);
            texts.insert(file, (text, code));
        }
        let mut users = HashMap::<usize, BTreeSet<usize>>::new();
        all.iter().enumerate().for_each(|(i, b)| b.uses.iter().chain(&b.text_uses).for_each(|&u| _ = users.entry(u).or_default().insert(i)));
        let mut exports = HashMap::<usize, Vec<Place>>::new();
        for (w, b) in blocks.exports.iter().flatten().filter_map(|(w, b)| Some((w, (*b)?))) {
            exports.entry(b).or_default().push(word_place(&texts[w.file.as_str()].0, &w.file, w.start, w.end));
        }
        // several names: all are the shortest one with something behind it (`@[reassoc]`: `foo_assoc`)
        let mut more = HashMap::<usize, Vec<&str>>::new();
        let mut name = HashMap::<usize, &str>::new();
        for (i, b) in all.iter().enumerate() {
            let Some(n) = b.names.iter().min_by_key(|n| n.len()) else { continue };
            let ends: Option<Vec<&str>> = b.names.iter().filter(|x| *x != n).map(|x| x.strip_prefix(n.as_str()).filter(|e| *e == "_assoc")).collect();
            if let Some(ends) = ends {
                name.insert(i, n);
                if !ends.is_empty() {
                    more.insert(i, ends);
                }
            }
        }
        let files: HashMap<String, String> = tree.modules().into_iter().map(|(m, f)| (f, m)).collect();
        let sees = Sees::read(tree)?;
        let mut lasts = HashMap::<&str, BTreeSet<(&str, Option<usize>)>>::new();
        let last = |n: &'_ str| n.rfind('.').map_or(0, |k| k + 1);
        for (m, f) in facts.iter().flat_map(|(m, fs)| fs.iter().map(move |f| (m, f))) {
            let n = public(&f.n);
            lasts.entry(&n[last(n)..]).or_default().insert((n, sees.index.get(m).copied()));
        }
        for n in facts.values().flatten().flat_map(|f| f.u.iter().map(String::as_str)).filter(|n| !fact.contains_key(n) && !n.starts_with("_private.")) {
            lasts.entry(&n[last(n)..]).or_default().insert((n, None));
        }
        let mut spaces = HashMap::<&str, BTreeSet<String>>::new();
        for (f, (_, code)) in &texts {
            let mut inside: Vec<String> = vec![];
            for l in code.lines() {
                match opener(l) {
                    Some(("namespace", n)) => inside.push(n.into()),
                    Some(("section", _)) => inside.push(String::new()),
                    _ if starts_with_word(l, &["end"]) => _ = inside.pop(),
                    _ => {}
                }
                let here = inside.iter().filter(|n| !n.is_empty()).cloned().collect::<Vec<_>>().join(".");
                let out = spaces.entry(f).or_default();
                out.extend(prefixes(&here).filter(|p| !p.is_empty()).map(String::from));
                if starts_with_word(l, &["open", "p2m_open"]) && !l.contains('(') {
                    let new: Vec<String> = tokens(l).skip(1).flat_map(|t| std::iter::once(t.to_string()).chain(prefixes(&here).map(move |p| format!("{p}.{t}")))).collect();
                    out.extend(new);
                }
            }
        }
        let (mut seen, mut twice, mut root) = (BTreeSet::new(), BTreeSet::new(), BTreeSet::new());
        for f in facts.values().flatten() {
            if !seen.insert(public(&f.n)) {
                twice.insert(public(&f.n));
            }
            root.extend(f.u.iter().map(String::as_str).chain([f.n.as_str()]).filter(|u| !u.contains('.')));
        }
        let mut holders = HashMap::<&str, Vec<usize>>::new();
        name.iter().filter(|x| twice.contains(public(x.1))).for_each(|(i, n)| holders.entry(public(n)).or_default().push(*i));
        let first = same.iter().map(|(n, g)| (n.as_str(), g.first.as_str())).collect();
        let leave = match tree.config.direct.as_ref().and_then(|d| d.leave.as_ref()) {
            Some(path) => std::fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?.lines().map(|l| l.trim().to_string()).filter(|l| !l.is_empty()).collect(),
            None => HashSet::new(),
        };
        Ok(Find { leave, more, first, holders, freed: BTreeSet::new(), peers: BTreeSet::new(), lasts, spaces, files, all, name, fact, texts, users, exports, aliased: blocks.aliases.iter().map(|x| x.1).collect(), into: HashMap::new(), through: BTreeSet::new(), proof: HashMap::new(), sees, sees_first: Sees::read(tree)?, left: HashMap::new(), twice, root, owner: all.iter().enumerate().flat_map(|(i, b)| b.names.iter().map(move |n| (n.as_str(), i))).collect(), rests: None })
    }

    pub fn code(&self, i: usize) -> &str {
        &self.texts[self.all[i].file.as_str()].1[self.all[i].start..self.all[i].end]
    }

    pub fn module(&self, i: usize) -> usize {
        self.sees.index[&self.all[i].module]
    }

    /// Where its text begins, also when it goes to the place of its proof.
    pub fn start(&self, i: usize) -> usize {
        self.all[*self.proof.get(&i).unwrap_or(&i)].start
    }

    /// The text before the name: docstring, attributes, `private`, `theorem`.
    fn head(&self, i: usize) -> Option<(usize, usize)> {
        let (b, code) = (&self.all[i], self.code(i));
        let key = words(code).find(|w| w.1 == b.kind)?.0 + b.kind.len();
        let name = key + code[key..].find(|c: char| !c.is_whitespace())?;
        let end = name + code[name..].find(|c: char| c.is_whitespace() || ":({[⦃".contains(c))?;
        // the dot of `foo.{u, v}` belongs to the universes
        Some((b.start + name, b.start + name + code[name..end].trim_end_matches('.').len()))
    }

    pub fn may_go(&self, i: usize) -> Why<()> {
        let b = &self.all[i];
        match &b.keep {
            Some(Keep::Outside) => return Err("its name occurs in files outside that import the block".into()),
            Some(Keep::Frozen | Keep::Protected) => return Err("frozen".into()),
            Some(Keep::Kind(_)) => return Err("not a theorem or a definition".into()),
            Some(Keep::Named) => return Err("named between declarations (notation, attribute, ...)".into()),
            _ => {}
        }
        if b.in_syntax {
            return Err("named in a notation or macro".into());
        }
        if !matches!(b.kind.as_str(), "theorem" | "lemma" | "def" | "abbrev" | "instance") {
            return Err("not a theorem or a definition".into());
        }
        if b.names.iter().map(String::as_str).chain(self.name.get(&i).copied()).any(|n| self.leave.contains(n)) {
            return Err("left out by hand or by a check (`leave`)".into());
        }
        if self.aliased.contains(&i) {
            return Err("it has a second name".into());
        }
        Ok(())
    }

    /// Else: the arguments with another name, old and new, and how a call is written if other arguments are explicit. The order is the same:
    /// two statements count as equal only place by place.
    fn alike(&self, gone: usize, kept: usize) -> Why<(Vec<(String, String)>, Option<Call>)> {
        let a = &self.all[gone];
        let (Some(x), Some(y)) = (self.name.get(&gone), self.name.get(&kept)) else { return Err("one text makes several names".into()) };
        let same = |s: &&&str| {
            let of = |n: &str| self.first.get(format!("{n}{s}").as_str()).copied();
            of(x).is_some() && of(x) == of(y)
        };
        let ends = |i: usize| self.more.get(&i).into_iter().flatten();
        if ends(gone).any(|s| !ends(kept).any(|t| t == s)) || !ends(gone).all(|s| same(&s)) {
            return Err("its attributes make names that the other one does not have".into());
        }
        let (x, y) = (self.fact[x], self.fact[y]);
        let bracket = |b: &String| b.chars().last().filter(|c| "{⦃[".contains(*c));
        let differ = x.b.len() != y.b.len() || x.b.iter().zip(&y.b).any(|(p, q)| bracket(p) != bracket(q));
        // `(n)` against `{n}`: each call is written anew; other brackets, or further names that take arguments themselves, are left alone
        if differ && (x.b.len() != y.b.len() || ends(gone).next().is_some() || x.b.iter().zip(&y.b).any(|(p, q)| bracket(p) != bracket(q) && [p, q].iter().any(|b| matches!(bracket(b), Some('[' | '⦃'))))) {
            return Err("explicit and implicit arguments differ".into());
        }
        if a.attributes.split(", ").any(|x| !x.is_empty() && !self.has(kept, x) && !starts_with_word(x, &HERE)) {
            return Err("it has an attribute that the other one does not have".into());
        }
        let class = |i: usize| (x.k == "def").then(|| (self.all[i].kind.clone(), ["irreducible", "reducible"].map(|w| words(self.code(i)).any(|x| x.1 == w))));
        if class(gone) != class(kept) {
            return Err("one of them is opened more easily (`abbrev`, `irreducible`)".into());
        }
        let plain = |b: &String| b.trim_end_matches(['{', '⦃', '[']).to_string();
        let explicit = |b: &String| bracket(b).is_none();
        let call = differ.then(|| Call {
            term: "coverGx".to_string() + &x.b.iter().zip(&y.b).enumerate().filter(|(_, (_, q))| explicit(q)).map(|(k, (p, _))| if explicit(p) { format!(" cover{k}x") } else { " _".into() }).collect::<String>(),
            explicit: x.b.iter().enumerate().filter(|b| explicit(b.1)).map(|b| b.0).collect(),
        });
        Ok((x.b.iter().zip(&y.b).filter(|(p, _)| bracket(p) != Some('[')).map(|(p, q)| (plain(p), plain(q))).filter(|(p, q)| p != q).collect(), call))
    }

    pub fn has(&self, i: usize, attribute: &str) -> bool {
        self.all[i].attributes.split(", ").any(|x| x == attribute)
    }

    /// The line that lets `simp`, instance search, .. find `kept` where they found `gone`: `@[scoped simp]` counts only in its namespace,
    /// and `kept` can be in another one, or lack the attribute.
    fn here(&self, gone: usize, kept: usize) -> Option<String> {
        let near = |i: usize| {
            let (text, b) = (&self.texts[self.all[i].file.as_str()].1, &self.all[i]);
            let to = words(&text[b.start..b.end]).find(|w| w.1 == b.kind).map_or(b.start, |w| b.start + w.0);
            words(&text[b.start..to]).any(|w| matches!(w.1, "scoped" | "local"))
        };
        let mut what: Vec<&str> = self.all[gone].attributes.split(", ").filter(|x| starts_with_word(x, &HERE) && (near(kept) || !self.has(kept, x))).collect();
        if self.all[gone].kind == "instance" && (near(kept) || self.all[kept].kind != "instance") {
            what.push("instance");
        }
        let what: Vec<String> = what.into_iter().map(|w| format!("local {w}")).collect();
        (!what.is_empty()).then(|| format!("attribute [{}] {}\n", what.join(", "), public(self.name[&kept])))
    }

    /// Where the declaration or command at a place begins: there a line above it can stand.
    fn command(&self, file: &str, user: usize, place: usize) -> usize {
        let (text, code) = &self.texts[file];
        if user + 1 < self.all.len() {
            return with_prefix(text, self.all[user].start);
        }
        let mut at = text[..place].rfind('\n').map_or(0, |n| n + 1);
        while at > 0 && code[at..].starts_with([' ', '\t']) {
            at = text[..at - 1].rfind('\n').map_or(0, |n| n + 1);
        }
        at
    }

    /// `i` stays with its statement, and its proof becomes `apply kept`: for theorems that cannot go themselves. The rest from `:=` on.
    fn try_cite(&mut self, i: usize, kept: usize) -> Why<(Place, Vec<Place>)> {
        let (a, at, to) = (&self.all[i], self.module(i), self.module(kept));
        if matches!(a.keep, Some(Keep::Frozen | Keep::Protected)) {
            return Err("frozen".into());
        }
        let (Some(x), Some(y)) = (self.name.get(&i), self.name.get(&kept)) else { return Err("one text makes several names".into()) };
        if if at == to { self.start(kept) >= self.start(i) } else { self.sees.has(to, at) } {
            return Err("the other one stands below it".into());
        }
        let mut also = vec![];
        if y.starts_with("_private.") && at != to {
            also.push(self.opened(kept).ok_or("the other one is private in another file")?);
        }
        if self.clash(at, to).is_some() {
            return Err("a new import would bring a name that is there already".into());
        }
        // under the name of `i`, if its proof got that
        let p = *self.proof.get(&i).unwrap_or(&i);
        let (a, code) = (&self.all[p], self.code(p));
        let from = proof_start(code).ok_or("its proof has no `:=`")?;
        if public(x) == public(y) || code_lines(&code[from..]) < 4 {
            return Err("its proof is as short as a citation".into());
        }
        let put = match self.arguments(p, kept, &code[..from]) {
            Some(names) => {
                let term = format!("_root_.{}{}", public(y), names.iter().map(|n| format!(" {n}")).collect::<String>());
                let (first, column) = (term.chars().count(), code[..from].rsplit('\n').next().unwrap_or("").chars().count());
                format!(":={}{term}", if column + first + 3 <= 100 { " " } else { "\n  " })
            }
            None => format!(":= by\n  apply _root_.{} <;> assumption", public(y)),
        };
        self.sees.add(at, to);
        Ok((Place { file: a.file.clone(), start: a.start + from, end: a.end, put }, also))
    }

    /// What the explicit arguments of `kept` are called in `i`, whose text up to `:=` is `head`; those behind the colon (`: ∀ x, ..`)
    /// are left out. None: one of them has no name there, or a name with two meanings.
    fn arguments(&self, i: usize, kept: usize, head: &str) -> Option<Vec<String>> {
        let (x, y) = (&self.fact[self.name.get(&i)?].b, &self.fact[self.name.get(&kept)?].b);
        let bracket = |b: &String| b.chars().last().filter(|c| "{⦃[".contains(*c));
        let plain = |b: &String| b.trim_end_matches(['{', '⦃', '[']).to_string();
        let (own, statement) = binders(head);
        if x.len() != y.len() || own.contains("_") {
            return None;
        }
        // from here on they stand behind the colon
        let behind = if statement.trim_start().starts_with('∀') || statement.contains('→') {
            own.iter().filter_map(|n| x.iter().position(|b| plain(b) == *n)).max().map_or(0, |k| k + 1) // `p → q` is an argument `a`, too
        } else {
            x.len()
        };
        if x[behind..].iter().zip(&y[behind..]).any(|(a, b)| bracket(a) != bracket(b)) || behind == 0 && !x.is_empty() {
            return None;
        }
        let above = &self.texts[self.all[i].file.as_str()].1[..self.all[i].start];
        let settings: String = above.split("\nvariable").skip(1).map(|v| v.lines().enumerate().take_while(|(k, l)| *k == 0 || l.starts_with([' ', '\t'])).map(|l| format!("{}\n", l.1)).collect::<String>()).collect();
        let shared = binders(&settings).0;
        let known = |n: &String| own.contains(n.as_str()) || shared.contains(n.as_str());
        let names: Vec<String> = x[..behind].iter().zip(&y[..behind]).filter(|(_, b)| bracket(b).is_none()).map(|(a, _)| plain(a)).collect();
        names.iter().all(|n| known(n) && x[..if shared.contains(n.as_str()) { x.len() } else { behind }].iter().filter(|b| plain(b) == *n).count() == 1).then_some(names)
    }

    /// Can a file that imports this one look into the definition? In a `module` only with `@[expose]`, on it or on a section around it.
    fn exposed(&self, i: usize) -> bool {
        let (b, code) = (&self.all[i], &self.texts[self.all[i].file.as_str()].1);
        if b.kind != "def" || !is_module(code) {
            return true;
        }
        let own = self.head(i).map_or("", |h| &code[b.start..h.0]);
        if words(own).any(|w| matches!(w.1, "expose" | "no_expose")) {
            return words(own).any(|w| w.1 == "expose");
        }
        let mut around = vec![];
        for l in code[..b.start].lines() {
            let mut w = words(l).map(|w| w.1).skip_while(|w| matches!(*w, "expose" | "public" | "noncomputable" | "meta"));
            match w.next() {
                Some("section" | "namespace") if !l.starts_with([' ', '\t']) => around.push(words(l).any(|w| w.1 == "expose")),
                Some("end") if l.starts_with("end") => _ = around.pop(),
                _ => {}
            }
        }
        around.contains(&true)
    }

    /// `kept` is hidden where a user could look into `gone`: `simp [kept]`, `unfold`, `rfl` would fail there, so it gets `@[expose]`.
    fn uncover(&self, gone: usize, kept: usize, users: &[usize]) -> Why<Option<Place>> {
        let (a, b) = (&self.all[gone], &self.all[kept]);
        let looks = |u: &usize| { let f = &self.all[*u].file; *f != b.file && is_module(&self.texts[f.as_str()].1) && (*f == a.file || self.exposed(gone)) };
        if self.exposed(kept) || !users.iter().any(looks) {
            return Ok(None);
        }
        if matches!(b.keep, Some(Keep::Frozen | Keep::Protected)) {
            return Err("the other one hides its body, and is frozen".into());
        }
        if self.fact[self.name[&kept]].w.iter().any(|n| n.starts_with("_private.") && self.owner_of(n) != Some(kept)) {
            return Err("the other one hides its body, and that uses something private".into());
        }
        let code = self.code(kept);
        let to = self.head(kept).ok_or("the other one hides its body")?.0 - b.start;
        if words(&code[..to]).any(|w| w.1 == "no_expose") {
            return Err("the other one hides its body on purpose".into());
        }
        let place = |at: usize, len: usize, put: String| Place { file: b.file.clone(), start: b.start + at, end: b.start + at + len, put };
        if let Some(at) = code[..to].find("@[") {
            return Ok(Some(place(at, 2, "@[expose, ".into())));
        }
        // a word is replaced, not put in, so that two merges can ask for it; `private` goes at the same time (`opened`)
        let (at, w) = words(&code[..to]).find(|w| w.1 != "private").ok_or("the other one hides its body")?;
        Ok(Some(place(at, w.len(), format!("@[expose] {w}"))))
    }

    /// The word `private` of a declaration goes, if its name is free without it.
    pub fn opened(&self, i: usize) -> Option<Place> {
        let (b, name) = (&self.all[i], public(self.name[&i]));
        // the other files that have the name: they lose it with the same merge, or never see this one
        let to = self.module(i);
        let free = |h: &usize| *h == i || self.peers.contains(h) || self.into.contains_key(h) || self.module(*h) != to && !self.sees.has(self.module(*h), to) && !self.sees.has(to, self.module(*h));
        if self.twice.contains(name) && !self.holders.get(name).is_some_and(|h| h.iter().all(free)) {
            return None;
        }
        let code = self.code(i);
        let (at, w) = words(code).take_while(|w| w.1 != b.kind).find(|w| w.1 == "private")?;
        let end = at + w.len() + code[at + w.len()..].find(|c: char| !c.is_whitespace())?;
        Some(Place { file: b.file.clone(), start: b.start + at, end: b.start + end, put: String::new() })
    }

    /// Does `open NS (short)` for `new` leave the short name with a second meaning in this file, through a namespace that is open there?
    fn two_meanings(&self, short: &str, new: &str, old: &str, file: &str, to: usize) -> bool {
        let (Some(others), Some(spaces)) = (self.lasts.get(short.rsplit('.').next().unwrap_or(short)), self.spaces.get(file)) else { return false };
        let own = self.sees.index[&self.files[file]];
        let seen = |m: usize| m == own || m == to || self.sees.has(own, m) || self.sees.has(to, m);
        others.iter().filter(|(n, m)| *n != new && *n != old && m.is_none_or(seen) && ends(n, short)).any(|(n, _)| {
            let space = n[..n.len() - short.len()].trim_end_matches('.');
            !space.is_empty() && spaces.contains(space)
        })
    }

    /// When the module `user` imports `to`: a name that would then stand twice where both are seen. A private one counts, too, beside a public one.
    pub fn clash(&self, user: usize, to: usize) -> Option<&str> {
        let sees = |a: usize, b: usize| a == b || self.sees.has(a, b);
        let open = |i: usize| self.freed.contains(&i) || !self.name.get(&i).is_some_and(|n| n.starts_with("_private."));
        if sees(user, to) {
            return None;
        }
        let stays = |i: &&usize| !self.into.contains_key(i) && !self.peers.contains(i);
        self.holders.iter().find(|(_, all)| {
            all.iter().filter(|&&p| open(p) && sees(to, self.module(p)) && !sees(user, self.module(p))).any(|&p| {
                all.iter().filter(stays).filter(|&&x| x != p).any(|&x| {
                    let m = self.module(x);
                    sees(m, user) || open(x) && self.sees.index.values().any(|&w| sees(w, user) && sees(w, m))
                })
            })
        }).map(|x| *x.0)
    }

    /// The changed places when `gone` goes and `kept` stays; adds the imports to the table.
    pub fn try_merge(&mut self, gone: usize, kept: usize, call: Option<&Call>) -> Why<(Vec<Place>, Merge)> {
        self.may_go(gone)?;
        self.through.clear();
        let mut through = BTreeSet::new();
        let general = call.is_some();
        let (other_names, fit) = if general { (vec![], None) } else { self.alike(gone, kept)? };
        let call = call.or(fit.as_ref());
        let (a, b, at, to) = (&self.all[gone], &self.all[kept], self.module(gone), self.module(kept));
        let (old, new) = (public(self.name[&gone]).to_string(), public(self.name[&kept]).to_string());
        let empty = BTreeSet::new();
        let users: Vec<usize> = self.users.get(&gone).unwrap_or(&empty).iter().copied().collect();
        let private = self.name[&kept].starts_with("_private.");
        if general {
            // the general one may stand below, if all callers stand below that
            if users.contains(&kept) {
                return Err("the general one is proved from it".into());
            }
            if users.iter().any(|&u| self.all[u].file == b.file && self.start(u) < self.start(kept)) {
                return Err("a caller stands above the general one".into());
            }
        } else if if at == to { self.start(kept) > a.start } else { self.sees.has(to, at) } {
            return Err("the other one stands below it".into());
        }
        let roots = self.all.len() - 1;
        let users: Vec<usize> = users.into_iter().filter(|&u| u != roots).collect();
        let mut opened = None;
        if private && (at != to || users.iter().any(|&u| self.module(u) != to)) {
            opened = Some(self.opened(kept).ok_or("the other one is private in another file")?);
        }
        if users.iter().any(|&u| self.sees.has(to, self.module(u)) && self.module(u) != to) {
            return Err("an import would make a circle".into());
        }
        if opened.is_some() {
            self.freed.insert(kept);
        }
        if let Some(name) = users.iter().map(|&u| self.module(u)).chain([at].into_iter().filter(|_| a.quiet || opened.is_some())).collect::<BTreeSet<_>>().into_iter().find_map(|u| self.clash(u, to).map(String::from)) {
            if opened.is_some() {
                self.freed.remove(&kept);
            }
            return Err(format!("a new import would bring a name that is there already: {}", name.rsplit('.').next().unwrap_or("")));
        }
        let uncovered = if general { None } else { self.uncover(gone, kept, &users)? };
        let same_name = old == new && call.is_none();
        let (text, code) = &self.texts[a.file.as_str()];
        let scope = scope_end(code, with_prefix(text, a.start));
        let mut places: Vec<Place> = vec![];
        let (mut shorts, mut args, mut renames) = (vec![], vec![], vec![]);
        let here = self.here(gone, kept);
        if let Some(line) = &here {
            for u in users.iter().map(|&u| &self.all[u]).filter(|u| u.file != a.file || u.start >= scope) {
                let (text, code) = &self.texts[u.file.as_str()];
                let at = with_prefix(text, u.start);
                shorts.push(Short { file: u.file.clone(), place: u.start, at, until: scope_end(code, at), line: line.clone() });
            }
        }
        // a lemma that holds by definition leaves no trace where `simp` uses it: the line stands wherever its namespace is opened again
        if let (Some(line), true, Some((space, _))) = (&here, a.quiet, old.rsplit_once('.')) {
            for (at, _) in code.match_indices('\n').filter(|x| x.0 + 1 >= a.end) {
                let first = code[at + 1..].lines().next().unwrap_or("");
                let next = at + 1 + first.len() + 1;
                if starts_with_word(first, &["open", "namespace"]) && tokens(first).skip(1).any(|t| ends(space, t)) && !first.trim_end().ends_with(" in") && !first.contains('(') && next < code.len() && !code[next..].starts_with([' ', '\t']) {
                    let until = scope_end(code, next);
                    if words(&code[next..until]).any(|w| matches!(w.1, "simp" | "simpa" | "dsimp" | "simp_rw")) {
                        shorts.push(Short { file: a.file.clone(), place: next, at: next, until, line: line.clone() });
                    }
                }
            }
        }
        let pairs: Vec<(String, String)> = std::iter::once("").chain(self.more.get(&gone).into_iter().flatten().copied()).map(|s| (format!("{old}{s}"), format!("{new}{s}"))).collect();
        let last_of = |n: &str| n.rsplit('.').next().unwrap_or(n).to_string();
        for (w, user) in &a.named {
            let w = &without_at(w, &self.texts[w.file.as_str()].0);
            let file = &self.texts[w.file.as_str()].0;
            let whole = file.get(w.start..w.end).unwrap_or("");
            let written = whole.strip_prefix("_root_.").unwrap_or(whole);
            if !other_names.is_empty() && *user != roots {
                // `(x := ..)` in this call gets the name it has there; one behind another name is of that one; one behind neither or both is not understood
                let (t, from) = (self.code(*user), self.start(*user));
                let code = &self.texts[w.file.as_str()].1;
                let mine: BTreeSet<usize> = a.named.iter().filter(|x| x.1 == *user && x.0.file == w.file).flat_map(|x| crate::calls::named(code, x.0.end)).collect();
                let this = crate::calls::named(code, w.end);
                let ends: BTreeSet<usize> = a.named.iter().filter(|x| x.0.file == w.file).map(|x| x.0.end).collect();
                let others: BTreeSet<usize> = if self.all[*user].file != w.file { BTreeSet::new() } else {
                    tokens(t).map(|x| x.as_ptr() as usize - t.as_ptr() as usize + from + x.len()).filter(|e| !ends.contains(e)).flat_map(|e| crate::calls::named(code, e)).collect()
                };
                for (at, x) in words(t).map(|(i, x)| (i, &t[i..i + x.len() + t[i + x.len()..].len() - t[i + x.len()..].trim_start_matches('\'').len()])).filter(|(i, x)| t[..*i].trim_end().ends_with('(') && t[i + x.len()..].trim_start().starts_with(":=")).map(|x| (from + x.0, x.1)) {
                    let Some((_, q)) = other_names.iter().find(|n| n.0 == x) else { continue };
                    if others.contains(&at) && !mine.contains(&at) {
                        continue;
                    }
                    if self.all[*user].file != w.file || !mine.contains(&at) || others.contains(&at) || !words(&self.texts[b.file.as_str()].1).any(|y| y.1 == q.trim_end_matches('\'')) {
                        return Err("a call writes `(x := ...)` with a name that the other one does not have".into());
                    }
                    if this.contains(&at) {
                        renames.push(Place { file: w.file.clone(), start: at, end: at + x.len(), put: q.clone() });
                    }
                }
            }
            if same_name {
                continue;
            }
            if *user == roots {
                let line = &self.texts[w.file.as_str()].1[self.command(&w.file, roots, w.start)..w.start];
                if starts_with_word(line, &["open", "export", "p2m_open", "end"]) || line.contains("attribute [-") {
                    return Err("named between declarations (`open .. (foo)`, `export`)".into());
                }
            }
            // `foo.mp`: the part that names it
            let Some((old, new, short)) = pairs.iter().find_map(|(o, n)| Some((o, n, prefixes(written).find(|p| ends(o, p))?))) else { return Err("written with another name or through a value (`h.foo`)".into()) };
            let last = &last_of(new)[..];
            // with other arguments, too, only the name in front of its arguments can be written anew
            if call.is_some() && file[..w.start].ends_with('.') {
                return Err("written with another name or through a value (`h.foo`)".into());
            }
            if file[..w.start].ends_with('.') {
                // `h.foo` is looked for beside the type of `h`: there the other one has to be, under any last name
                let renamed = Place { file: w.file.clone(), start: w.start, end: w.start + short.len(), put: last.into() };
                let space = |n: &str| n.rsplit_once('.').map(|x| x.0.to_string());
                if !short.contains('.') && space(old) == space(new) {
                    places.push(renamed);
                    continue;
                }
                let up = |i: usize| self.name[&i].rsplit_once('.').and_then(|x| self.name.iter().find(|n| *n.1 == x.0)).map(|n| *n.0);
                // the type is the same and only the space around it differs: `open B (T.foo)` finds it in place of `A.T.foo`
                if let Some(both) = Some(old).filter(|_| !short.contains('.') && last_of(old) == last).and_then(|_| self.around_type(gone, old, new)).filter(|b| !self.two_meanings(b, new, old, &w.file, to)) {
                    let at = self.command(&w.file, *user, w.start);
                    shorts.push(Short { file: w.file.clone(), place: w.start, at, until: scope_end(&self.texts[w.file.as_str()].1, at), line: format!("open {} ({both})\n", &new[..new.len() - both.len() - 1]) });
                    continue;
                }
                if up(gone).is_some_and(|p| self.into.get(&p).copied() == up(kept) && up(kept).is_some()) && !short.contains('.') {
                    through.extend(up(gone));
                    if last_of(old) != last {
                        places.push(renamed);
                    }
                    continue;
                }
                return Err("written with another name or through a value (`h.foo`)".into());
            }
            let rooted = whole.len() != written.len();
            if let Some(c) = call {
                let name = w.start + whole.len() - written.len();
                args.extend(c.places(&w.file, &self.texts[w.file.as_str()].1, (w.start, name + short.len()))?);
            }
            let (long, near) = (new.len() > LONG, w.file == a.file && w.start < scope);
            let kept_short = if ends(&new, short) { Some(short).filter(|s| !self.root.contains(s)) } else { Some(last).filter(|l| long && !self.root.contains(l) && !tokens(&self.texts[w.file.as_str()].1).any(|t| t.split('.').any(|x| x == *l))) };
            if let Some(name) = kept_short.filter(|n| !rooted && new.len() > n.len() && (long || near) && !self.two_meanings(n, new, old, &w.file, to)) {
                let code = &self.texts[w.file.as_str()].1;
                let at = self.command(&w.file, *user, w.start);
                shorts.push(Short { file: w.file.clone(), place: w.start, at, until: scope_end(code, at), line: format!("open {} ({name})\n", &new[..new.len() - name.len() - 1]) });
                if name != short {
                    places.push(Place { file: w.file.clone(), start: w.start, end: w.start + short.len(), put: name.into() });
                }
                continue;
            }
            let start = w.start + if rooted { "_root_.".len() } else { 0 };
            places.push(Place { file: w.file.clone(), start, end: start + short.len(), put: new.clone() });
        }
        // the same word in the same declaration, where Lean leaves no place: in a proof inside a statement, ...
        let seen: BTreeSet<(&str, usize)> = a.named.iter().map(|(w, _)| (w.file.as_str(), without_at(w, &self.texts[w.file.as_str()].0).start)).collect();
        for p in places.clone().iter().filter(|p| p.start < p.end) {
            let (text, code) = &self.texts[p.file.as_str()];
            let old = &text[p.start..p.end];
            for u in users.iter().filter(|&&u| self.all[u].file == p.file && (self.all[u].start..self.all[u].end).contains(&p.start)) {
                let from = self.all[*u].start;
                for (i, t) in tokens(&code[from..self.all[*u].end]).map(|t| (t.as_ptr() as usize - code[from..].as_ptr() as usize, t)).filter(|x| x.1 == old && !seen.contains(&(p.file.as_str(), from + x.0)) && !code[..from + x.0].ends_with('.')) {
                    // `foo := ..` in a structure or a call: the name of a field or an argument
                    if code[from + i + t.len()..].trim_start().starts_with(":=") {
                        continue;
                    }
                    let new = Place { file: p.file.clone(), start: from + i, end: from + i + t.len(), put: p.put.clone() };
                    if !places.contains(&new) {
                        if let Some(c) = call {
                            args.extend(c.places(&new.file, code, (new.start, new.end))?);
                        }
                        places.push(new);
                    }
                }
            }
        }
        if !a.words.is_empty() && b.attributes.contains("simp") {
            return Err("`attribute [-simp]` names it".into());
        }
        places.extend(a.words.iter().map(|w| word_place(&self.texts[w.file.as_str()].0, &w.file, w.start, w.end)));
        if old != new {
            places.extend(self.exports.get(&gone).into_iter().flatten().cloned());
        }
        self.through = through;
        places.extend(args);
        places.extend(renames);
        places.extend(opened);
        places.extend(uncovered);
        let mut at: Vec<(String, usize)> = users.iter().map(|&u| (self.all[u].file.clone(), self.all[u].start)).collect();
        at.extend(a.named.iter().filter(|x| x.1 == roots).map(|x| (x.0.file.clone(), x.0.start)));
        if here.is_some() || a.quiet {
            at.push((a.file.clone(), a.end));
        }
        let merge = Merge {
            module: b.module.clone(),
            users: at,
            short: shorts,
            more: vec![],
        };
        for m in users.iter().map(|&u| self.module(u)).collect::<BTreeSet<_>>() {
            self.sees.add(m, to);
        }
        Ok((places, merge))
    }

    /// `T.foo` of `A.T.foo` and `B.T.foo`, when its text names a `T`: `x.foo` is looked for as `T.foo`.
    fn around_type<'b>(&self, gone: usize, old: &str, new: &'b str) -> Option<&'b str> {
        let code = self.code(gone);
        std::iter::successors(Some(new), |n| n.split_once('.').map(|x| x.1)).filter(|e| ends(old, e) && e.len() < old.len()).find(|e| e.rsplit_once('.').is_some_and(|(ty, _)| tokens(code).any(|c| c == ty)))
    }

    /// `about`, from a table.
    fn rests_on(&self, rests: &HashMap<usize, Vec<Rest>>, gone: usize, kept: usize) -> Why<BTreeSet<usize>> {
        let (stays, mut out) = (|d: usize| self.into.get(&d).copied().unwrap_or(d), BTreeSet::new());
        let of = |i: usize| rests.get(&i).map_or(&[][..], |r| r);
        // both rows are measured against the one that should stay
        let mut pairs = vec![];
        for (a, b) in [(gone, kept), (kept, gone)] {
            for (c, k) in of(a) {
                let same: Vec<_> = of(b).iter().filter(|r| r.1.0 == k.0).map(|r| &r.0).collect();
                pairs.extend(if same.is_empty() { vec![(c, k)] } else { same.into_iter().map(|o| (c, o)).collect() });
            }
        }
        for (x, y) in pairs.into_iter().filter(|(x, y)| x.0 != y.0) {
            let (Some(p), Some(q)) = (x.1, y.1) else { return Err("it is about a definition that stays: the same one is outside, in a library or a file that is not here".into()) };
            if stays(p) != stays(q) {
                let why = [p, q].iter().find_map(|d| self.left.get(d)).map_or("its copies are not the same for the reader", |w| w);
                return Err(format!("it is about a definition that stays: {why}"));
            }
            out.extend([p, q].into_iter().filter(|d| p != q && self.into.contains_key(d)));
        }
        Ok(out)
    }

    /// The declaration a constant comes from (`foo` for `foo._proof_1`, `foo.mk`), if it stands in a text that is here.
    fn owner_of(&self, n: &str) -> Option<usize> {
        let short = public(n);
        prefixes(short).find_map(|p| self.owner.get(&n[..n.len() - short.len() + p.len()])).copied()
    }

    /// Are the two about the same constants once everything planned so far is merged? `rw` and `simp` do not see through two that are only equal.
    /// Every constant of the statement (of a definition: of its value, too) counts, private or not, with a text here or without. Else: which merges
    /// that rests on.
    fn about(&self, gone: usize, kept: usize) -> Why<BTreeSet<usize>> {
        if let Some(r) = &self.rests {
            return self.rests_on(r, gone, kept);
        }
        // a proof that a statement names is never looked at; what comes from the two themselves is the merge in work
        let of = |i: usize| -> Vec<(&str, Option<usize>)> {
            let named = self.name.get(&i).and_then(|n| self.fact.get(n)).map_or(&[][..], |f| &f.w);
            named.iter().map(String::as_str).filter(|n| self.fact.get(n).is_none_or(|f| f.k != "theorem")).map(|n| (n, self.owner_of(n))).filter(|x| x.1 != Some(gone) && x.1 != Some(kept)).collect()
        };
        let same = |x: &(&str, Option<usize>), y: &(&str, Option<usize>)| x.0 == y.0 || x.1.is_some() && x.1.map(|d| self.into.get(&d).copied().unwrap_or(d)) == y.1.map(|d| self.into.get(&d).copied().unwrap_or(d));
        let (a, b, mut out) = (of(gone), of(kept), BTreeSet::new());
        for (from, to) in [(&a, &b), (&b, &a)] {
            for x in from {
                let Some(y) = to.iter().find(|y| y.0 == x.0).or_else(|| to.iter().find(|y| same(x, y))) else {
                    let twins = [Some(x), to.iter().find(|y| self.first.contains_key(x.0) && self.first.get(y.0) == self.first.get(x.0))];
                    let why = twins.into_iter().flatten().find_map(|t| self.left.get(&t.1?)).map_or("its copies are not merged", |w| w);
                    return Err(format!("it is about a definition that stays: {why}"));
                };
                if x.0 != y.0 {
                    out.extend([x.1, y.1].into_iter().flatten().filter(|d| self.into.contains_key(d)));
                }
            }
        }
        Ok(out)
    }

    /// `foo` only cites `proof`, which says the same in the same file: the proof gets the name, `foo` goes.
    fn try_name(&self, foo: usize, proof: usize) -> Why<Vec<Place>> {
        let (f, p) = (&self.all[foo], &self.all[proof]);
        if matches!(f.keep, Some(Keep::Frozen | Keep::Protected)) {
            return Err("frozen".into());
        }
        self.may_go(proof)?;
        let (names, call) = self.alike(proof, foo)?;
        if !names.is_empty() || call.is_some() {
            return Err("names of arguments differ".into());
        }
        if self.exports.contains_key(&proof) || !p.words.is_empty() {
            return Err("the proof is named in a list".into());
        }
        let (Some(from), Some(to)) = (self.head(foo), self.head(proof)) else { return Err("the name was not found in the text".into()) };
        let new = public(self.name[&foo]);
        if self.twice.contains(new) {
            return Err("its name exists twice, once private".into());
        }
        // inside `theorem _root_.A.b` the word `A.b` means the theorem itself, whatever it meant before
        let own = public(self.name[&proof]);
        let itself = |w: &str| w == new || prefixes(own).filter(|n| !n.is_empty() && *n != own).any(|n| new.strip_prefix(n).and_then(|r| r.strip_prefix('.')) == Some(w));
        let cited = p.uses.iter().chain(&p.text_uses).filter(|&&u| u != foo && u != proof);
        if cited.flat_map(|&u| &self.all[u].named).filter(|x| x.1 == proof).any(|(w, _)| itself(self.texts[w.file.as_str()].0[w.start..w.end].trim_start_matches('@'))) {
            return Err("its proof says the new name in short for something else".into());
        }
        let head = self.texts[f.file.as_str()].0[f.start..from.0].to_string();
        let mut out = vec![Place { file: p.file.clone(), start: p.start, end: to.1, put: format!("{head}_root_.{new}") }];
        for (w, user) in p.named.iter().filter(|x| x.1 != foo) {
            let w = &without_at(w, &self.texts[w.file.as_str()].0);
            let text = &self.texts[w.file.as_str()].0;
            if !ends(public(self.name[&proof]), text[w.start..w.end].trim_start_matches("_root_.")) || text[..w.start].ends_with('.') || *user + 1 == self.all.len() {
                return Err("the proof is used in a way the text does not settle".into());
            }
            out.push(Place { file: w.file.clone(), start: w.start, end: w.end, put: format!("_root_.{new}") });
        }
        Ok(out)
    }
}

/// Lean counts the `@` of `@foo` to the name.
fn is_module(code: &str) -> bool {
    code.split_whitespace().next() == Some("module")
}

fn without_at(w: &Word, text: &str) -> Word {
    Word { file: w.file.clone(), start: w.start + text[w.start..].starts_with('@') as usize, end: w.end }
}

/// Lines with something else than comments.
pub fn code_lines(code: &str) -> usize {
    code.lines().filter(|l| !l.trim().is_empty()).count()
}

#[derive(Default)]
pub struct Found {
    pub edits: Vec<Edit>,
    pub held: Vec<Held>,
    pub merges: BTreeMap<String, Merge>,
    /// Of a list.
    pub files: crate::listed::Files,
}

pub fn dedup(tree: &Tree, blocks: &Blocks, d: &Direct, inside: &BTreeSet<String>) -> Res<Found> {
    let (all, facts) = (&blocks.all, tree.facts()?);
    let same = match &d.equal {
        Some(path) => crate::equal::same(tree, d, path, &facts)?,
        None => crate::equal::as_facts(tree.same()?, &facts),
    };
    let mut find = Find::read(tree, blocks, &facts, &same)?;
    find.rests = d.equal.as_ref().map(|_| crate::equal::rests(all, &same));
    let group = |i: usize| all[i].names.iter().min_by_key(|n| n.len()).and_then(|n| same.get(n));

    let modules: HashMap<String, String> = tree.modules().into_iter().map(|(m, f)| (f, m)).collect();
    // the groups: what nothing uses is left to `drop`
    let (mut groups, mut planned) = (BTreeMap::<&str, Vec<usize>>::new(), BTreeMap::<&str, Vec<usize>>::new());
    for (i, b) in all.iter().enumerate().filter(|(i, b)| !blocks.dead[*i] && (d.here(&b.file) || d.equal.is_some() && group(*i).is_some() && !b.names.iter().any(|n| n.starts_with("_private.")))) {
        let n = b.names.iter().min_by_key(|n| n.len()).map_or("", |n| n);
        let g = same.get(n);
        groups.entry(g.map_or(n, |g| &g.first)).or_default().push(i);
        planned.entry(g.map_or(n, |g| &g.planned)).or_default().push(i);
    }
    // of a table also those of other files that are here: one can stay, none can go
    let more = |g: &Vec<usize>| g.len() > 1 && g.iter().any(|&i| d.here(&all[i].file));
    groups.retain(|_, g| more(g));
    planned.retain(|_, g| more(g));
    let is_def = |i: usize| !matches!(all[i].kind.as_str(), "theorem" | "lemma");
    let mut order: Vec<Vec<usize>> = groups.into_values().collect();
    // a definition below those it is made of
    order.sort_by_cached_key(|g| (!is_def(g[0]), g.iter().map(|&i| (find.sees.size(find.module(i)), all[i].start)).min(), g[0]));
    let lines = |f: &Find, i: usize| {
        let (text, code) = &f.texts[all[i].file.as_str()];
        let r = with_prefix(text, all[i].start)..with_blank_lines(text, all[i].end);
        (text[r.clone()].matches('\n').count(), code_lines(&code[r]))
    };
    let (mut edits, mut held, mut merges) = (vec![], vec![], BTreeMap::new());
    let mut sums = BTreeMap::<String, (usize, usize, usize)>::new();
    let (mut cited, mut uncited) = (BTreeSet::<usize>::new(), BTreeMap::<usize, String>::new());
    let mut count = |what: &str, x: (usize, usize)| {
        let s = sums.entry(what.into()).or_default();
        *s = (s.0 + 1, s.1 + x.0, s.2 + x.1);
    };
    for g in &planned {
        let size = |i: usize| lines(&find, i).1;
        let most = g.1.iter().copied().max_by_key(|&i| size(i));
        g.1.iter().filter(|&&i| Some(i) != most).for_each(|&i| count(if is_def(i) { "0 surplus, structures too: definitions, structures" } else { "0 surplus, structures too: theorems" }, lines(&find, i)));
    }
    for g in &order {
        let most = g.iter().copied().max_by_key(|&i| lines(&find, i).1);
        g.iter().filter(|&&i| Some(i) != most).for_each(|&i| count(if is_def(i) { "1 surplus for Lean as it is: definitions" } else { "1 surplus for Lean as it is: theorems" }, lines(&find, i)));
    }
    for g in &order {
        let mut gone = BTreeSet::<usize>::new();
        let mut fixed = BTreeSet::<usize>::new();
        let mut why = BTreeMap::<usize, String>::new();
        let mut based = BTreeSet::<usize>::new(); // cited by those that stay
        let edit = |f: &Find, i: usize, also: Vec<Place>, needs: Vec<String>, kept: usize| {
            let (b, text) = (&all[i], &f.texts[all[i].file.as_str()].0);
            let (start, end) = (with_prefix(text, b.start), with_blank_lines(text, b.end));
            let names = [i, kept].iter().flat_map(|&k| all[k].public_names()).map(String::from).collect();
            Edit { file: b.file.clone(), start, end, id: format!("{} -> {}", b.id(), all[kept].id()), names, also, needs, lines: lines(f, i).1, mark: if b.simp { "@[simp]".into() } else { String::new() }, quiet: b.simp, ..Default::default() }
        };
        let wanted = |i: usize| d.here(&all[i].file) && (inside.is_empty() || inside.contains(&all[i].file));
        let key = |f: &Find, i: usize| {
            let n = all[i].names.first().map_or("", |n| n);
            let rank = group(i).map_or(0, |g| g.rank);
            (rank > 1 || d.here(&all[i].file) && f.may_go(i).is_ok(), rank, n.starts_with("_private."), f.sees.size(f.module(i)), f.module(i), f.start(i), std::cmp::Reverse(f.users.get(&i).map_or(0, |u| u.len())), n.len(), i)
        };
        let mut by = g.clone();
        by.sort_by_cached_key(|&i| key(&find, i));
        find.peers = g.iter().copied().collect();
        let mut merge = |find: &mut Find, i: usize, kept: usize, (also, merge, on): (Vec<Place>, Merge, BTreeSet<usize>), edits: &mut Vec<(usize, Edit)>| {
            find.through.extend(on);
            let mut e = edit(find, i, also, vec![], kept);
            e.put = find.here(i, kept).map_or(String::new(), |l| l + "\n");
            merges.insert(e.label(), merge);
            for (_, t) in edits.iter_mut().filter(|t: &&mut (usize, Edit)| find.through.contains(&t.0)) {
                t.needs.push(e.label());
            }
            edits.push((i, e));
            find.into.insert(i, kept);
        };
        // a theorem that only cites the one above it
        for &foo in by.iter().filter(|&&i| wanted(i)) {
            if all[foo].hidden || is_def(foo) {
                continue;
            }
            // one of these in another file has its name already: this one goes there
            if let Some((k, m)) = by.iter().take_while(|&&k| k != foo).filter(|k| !gone.contains(k) && find.proof.contains_key(k) && all[**k].file != all[foo].file).copied().collect::<Vec<_>>().into_iter().find_map(|k| Some((k, find.about(foo, k).and_then(|on| find.try_merge(foo, k, None).map(|(also, merge)| (also, merge, on))).ok()?))) {
                count("4 merged: theorems", lines(&find, foo));
                merge(&mut find, foo, k, m, &mut edits);
                gone.insert(foo);
                continue;
            }
            // what it cites, what that cites, ..: the last one has the proof
            let mut chain = vec![foo];
            while let Some(&p) = g.iter().find(|&&p| {
                let above = chain[chain.len() - 1];
                p != above && all[p].file == all[above].file && all[p].start < all[above].start && all[above].uses.contains(&p) && all[p].hidden && !gone.contains(&p) && !fixed.contains(&p)
            }) {
                chain.push(p);
            }
            for &p in chain[1..].iter().rev() {
                match find.try_name(foo, p) {
                    Ok(also) => {
                        let mut e = edit(&find, foo, also, vec![], p);
                        e.id = format!("{} := its proof", all[foo].id());
                        count("2 a proof gets its public name", lines(&find, foo));
                        find.proof.insert(foo, p);
                        edits.push((foo, e));
                        gone.insert(p); // under this name
                        fixed.insert(foo);
                        break;
                    }
                    Err(w) => _ = why.insert(p, w),
                }
            }
        }
        for &kept in &by {
            for &i in &by {
                if i == kept || gone.contains(&i) || fixed.contains(&i) || gone.contains(&kept) || !wanted(i) {
                    continue;
                }
                let merged = find.about(i, kept).and_then(|on| find.try_merge(i, kept, None).map(|(also, merge)| (also, merge, on)));
                match merged {
                    Ok(m) => {
                        count(if is_def(i) { "3 merged: definitions" } else { "4 merged: theorems" }, lines(&find, i));
                        merge(&mut find, i, kept, m, &mut edits);
                        gone.insert(i);
                        fixed.insert(kept);
                    }
                    Err(w) => _ = why.entry(i).or_insert(w),
                }
            }
        }
        // one that lost its `private` while another one with its name stays and sees it: nothing goes into it after all
        for &k in by.iter().filter(|k| find.freed.contains(k)) {
            let clash = by.iter().any(|&h| h != k && !gone.contains(&h) && public(find.name.get(&h).unwrap_or(&"")) == public(find.name[&k]) && find.sees.has(find.module(h), find.module(k)));
            if clash {
                for i in by.iter().copied().filter(|i| find.into.get(i) == Some(&k)).collect::<Vec<_>>() {
                    find.into.remove(&i);
                    gone.remove(&i);
                    edits.retain(|e| e.0 != i || merges.remove(&e.1.label()).is_none());
                    why.insert(i, "the other one is private in another file, and a third one has its name".into());
                }
            }
        }
        let long: Vec<usize> = by.iter().copied().filter(|&i| !is_def(i) && !gone.contains(&i) && wanted(i)).collect();
        for i in long {
            for &kept in by.iter().rev().filter(|&&k| k != i && !gone.contains(&k)) {
                // the same up to a structure is not enough to cite it
                let sealed = [i, kept].iter().filter_map(|k| find.fact.get(find.name.get(k)?)).flat_map(|f| &f.w).filter_map(|n| find.owner_of(n)).any(|d| words(find.code(d)).any(|w| w.1 == "irreducible"));
                let equal = if find.rests.is_some() || sealed { find.about(i, kept).map(|_| ()) } else { Ok(()) };
                let (body, also) = match equal.and_then(|_| find.try_cite(i, kept)) {
                    Ok(x) => x,
                    Err(w) => {
                        uncited.insert(i, w);
                        continue;
                    }
                };
                let (was, now) = (code_lines(&find.texts[body.file.as_str()].1[body.start..body.end]), code_lines(&body.put));
                let id = format!("{} := @{}", all[i].id(), all[kept].id());
                let names = [i, kept].iter().flat_map(|&k| all[k].public_names()).map(String::from).collect();
                merges.insert(format!("{}\t{id}", body.file), Merge { module: all[kept].module.clone(), users: vec![(all[i].file.clone(), all[i].start)], short: vec![], more: vec![] });
                edits.push((i, Edit { file: body.file, start: body.start, end: body.end, put: body.put, also, id, names, lines: was - now, ..Default::default() }));
                count("4 the proof becomes a citation", (was - now, was - now));
                cited.insert(i);
                based.insert(kept);
                break;
            }
        }
        let stays = by.iter().filter(|i| !gone.contains(i)).copied().collect::<Vec<_>>();
        if stays.len() > 1 {
            if let Some(w) = stays.first().and_then(|i| why.get(i)).filter(|_| is_def(g[0])) {
                find.left.insert(stays[0], w.split(": ").last().unwrap_or(w).into());
            }
            let first = stays.iter().find(|i| based.contains(i)).or(stays.iter().find(|i| !cited.contains(i))).copied();
            for &i in stays.iter().filter(|&&i| wanted(i) && !cited.contains(&i) && Some(i) != first) {
                let mut w = why.get(&i).cloned().unwrap_or("another one was merged into it".into());
                w += &uncited.get(&i).filter(|u| **u != w).map_or(String::new(), |u| format!("; not cited: {u}"));
                if is_def(i) {
                    find.left.insert(i, w.split(": ").last().unwrap_or(&w).into());
                }
                count(&format!("5 left: {w}"), lines(&find, i));
                held.push(Held { file: all[i].file.clone(), start: all[i].start, name: all[i].id(), why: w });
            }
        }
    }
    // Afterwards: `h.foo` is looked for beside the definition that is the type of `h`, so that one can only go when `foo` went as well;
    // and a line that nothing rests on is not worth a merge.
    let mut off = BTreeMap::<String, &str>::new();
    loop {
        let before = off.len();
        let on = || edits.iter().filter(|(i, e)| find.into.contains_key(i) && !cited.contains(i) && !off.contains_key(&e.label()));
        let gone: BTreeSet<usize> = on().map(|e| e.0).collect();
        let mut dotted = BTreeSet::<&str>::new();
        for (i, b) in all.iter().enumerate().filter(|x| !gone.contains(&x.0)) {
            if b.named.iter().any(|(w, _)| find.texts.get(w.file.as_str()).is_some_and(|t| t.0[..w.start].ends_with('.'))) {
                dotted.extend(find.name.get(&i).and_then(|n| public(n).rsplit_once('.')).map(|x| x.0));
            }
        }
        // file, module -> merges that need it imported, where the untouched text does not show it
        let mut asked = HashMap::<(&str, &str), usize>::new();
        let sees = |file: &str, module: &str| find.sees_first.has(find.sees.index[&modules[file]], find.sees.index[module]);
        for m in merges.iter().filter(|m| !off.contains_key(m.0)).map(|m| m.1) {
            m.users.iter().map(|u| u.0.as_str()).collect::<BTreeSet<_>>().into_iter().filter(|f| !sees(f, &m.module)).for_each(|f| *asked.entry((f, &m.module)).or_default() += 1);
        }
        // `open NS (a b)` is one line for several
        let space = |s: &Short| (s.file.clone(), s.at, s.line.split(" (").next().unwrap_or("").to_string());
        let mut opens = HashMap::<_, usize>::new();
        merges.iter().filter(|m| !off.contains_key(m.0)).for_each(|m| m.1.short.iter().map(space).collect::<BTreeSet<_>>().into_iter().for_each(|s| *opens.entry(s).or_default() += 1));
        let mut more = vec![];
        for (i, e) in on().filter(|x| is_def(x.0)) {
            let (old, new, m) = (public(find.name[i]), public(find.name[&find.into[i]]), &merges[&e.label()]);
            let cost = m.short.iter().map(space).collect::<BTreeSet<_>>().iter().filter(|s| opens.get(s) == Some(&1)).count() + e.put.trim().lines().count() + m.users.iter().map(|u| u.0.as_str()).collect::<BTreeSet<_>>().into_iter().filter(|f| asked.get(&(*f, m.module.as_str())) == Some(&1)).count();
            if old != new && dotted.contains(old) {
                more.push((e.label(), "something is found through it by `h.foo`, and that stays"));
            } else if e.lines <= cost && e.lines < 3 && e.needs.iter().all(|n| off.contains_key(n)) {
                more.push((e.label(), "it saves nothing: as many new lines, and nothing rests on it"));
            }
        }
        more.extend(edits.iter().filter(|(_, e)| off.contains_key(&e.label())).flat_map(|(_, e)| e.needs.iter().map(|n| (n.clone(), "it rests on a definition that stays after all"))));
        more.into_iter().for_each(|(id, w)| _ = off.entry(id).or_insert(w));
        if off.len() == before {
            break;
        }
    }
    for (i, e) in edits.iter().filter(|x| off.contains_key(&x.1.label())) {
        merges.remove(&e.label());
        held.push(Held { file: e.file.clone(), start: all[*i].start, name: all[*i].id(), why: off[&e.label()].into() });
    }
    edits.retain(|e| !off.contains_key(&e.1.label()));
    edits.iter_mut().for_each(|e| e.1.needs.retain(|n| !off.contains_key(n)));
    for (what, (n, plain, code)) in &sums {
        println!("{what}: {n} declarations, {plain} lines, {code} of code");
    }
    Ok(Found { edits: edits.into_iter().map(|x| x.1).collect(), held, merges, ..Default::default() })
}
