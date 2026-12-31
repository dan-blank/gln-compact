//! Who uses whom. A block is one declaration as written in the source, with everything Lean generated from it.
//! A use is a constant in a compiled term, or a name that Lean resolved in the text (the .ilean file): only the text shows
//! what stands in `simp` lists, in `open ... in` or in unused arguments.
use crate::{outside::{Outside, Second}, text::*, tree::Tree};
use auto_general::{Res, edit::Places, unreached};
use std::{
    collections::{BTreeMap, BTreeSet, HashMap},
    fmt,
};

/// Why a block is never deleted.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Keep {
    Protected,
    Instance,
    Kind(String),
    Attribute,
    /// Between the declarations, in a way that Lean does not resolve.
    Named,
    /// An `example` is about the same: it leaves nothing compiled that shows what its `simp` took.
    Example,
    /// `simp` can use it without a trace.
    Definitional,
    Outside,
    Frozen,
}

impl fmt::Display for Keep {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Keep::Protected => write!(f, "main statement or its file"),
            Keep::Instance => write!(f, "instance: found by type, not by name"),
            Keep::Kind(k) => write!(f, "kind `{k}` is not deleted by this version"),
            Keep::Attribute => write!(f, "attribute that makes it usable uncited"),
            Keep::Named => write!(f, "named outside a declaration (notation, attribute, ...)"),
            Keep::Example => write!(f, "an `example` can use it by simp"),
            Keep::Definitional => write!(f, "true by definition: simp can use it without a trace"),
            Keep::Outside => write!(f, "its name occurs in files outside that import the block"),
            Keep::Frozen => write!(f, "frozen"),
        }
    }
}

/// A word that must go with the declaration it names: bytes of a file.
pub struct Word {
    pub file: String,
    pub start: usize,
    pub end: usize,
}

#[derive(Default)]
pub struct Block {
    pub module: String,
    pub file: String,
    /// Bytes of the file.
    pub start: usize,
    pub end: usize,
    /// As in the compiled file, private ones with their long beginning.
    pub names: BTreeSet<String>,
    pub uses: BTreeSet<usize>,
    pub text_uses: BTreeSet<usize>,
    pub kind: String,
    pub instance: bool,
    /// Why it is never deleted.
    pub keep: Option<Keep>,
    /// Its attributes that are not harmless.
    pub attributes: String,
    /// ... but only because it is a `@[simp]` lemma.
    pub simp: bool,
    /// It holds by definition: `simp` uses it without a trace.
    pub quiet: bool,
    /// The last part of its name stands in a file outside.
    last_outside: bool,
    /// ... but no file outside can mean it.
    alike: bool,
    /// Somebody else uses it.
    pub used: bool,
    /// Where `attribute [-simp] ...` names it (only read for a block of a large repository).
    pub words: Vec<Word>,
    /// Where the text names it otherwise, and the block that stands there (only read for a block of a large repository).
    pub named: Vec<(Word, usize)>,
    /// Nobody outside can mean it: it is private, or the namespace it is in is not named there and is no declaration.
    pub hidden: bool,
    /// The text of a `notation` or macro names it: there Lean leaves no place.
    pub in_syntax: bool,
    /// A `local notation` or macro whose symbol is known.
    pub local: bool,
}

pub struct Blocks {
    /// The last one stands for everything outside the declarations; it is kept.
    pub all: Vec<Block>,
    /// Not reached from what is kept.
    pub dead: Vec<bool>,
    /// The words of each `p2m_export "NS" "a b"`, with the block each one names. A missing name is skipped there in silence.
    pub exports: Vec<Vec<(Word, Option<usize>)>>,
    /// The lines `p2m_alias "A" "B"`, with the block of B.
    pub aliases: Vec<(Word, usize)>,
}

const KINDS: [&str; 12] =
    ["theorem", "lemma", "def", "abbrev", "structure", "class", "inductive", "instance", "opaque", "axiom", "alias", "example"];

impl Block {
    /// A file outside can mean it by its own name, or by one that `p2m_export` or `p2m_alias` gives it: then its statement stays.
    pub fn meant_outside(&self) -> bool {
        self.last_outside && !self.alike
    }

    pub fn public_names(&self) -> BTreeSet<&str> {
        self.names.iter().map(|n| public(n)).collect()
    }

    pub fn id(&self) -> String {
        self.public_names().into_iter().collect::<Vec<_>>().join(" ")
    }

    /// The key of an edit that has this `id`.
    pub fn label(&self) -> String {
        format!("{}\t{}", self.file, self.id())
    }

    /// The keep list: what may be in use although nobody cites it. `code` is the text without comments and strings.
    fn classify(&mut self, code: &str, protect: &[String], outside: Option<&Outside>) {
        let own = &code[self.start..self.end];
        let key = words(own).find(|(i, w)| KINDS.contains(w) && !own[..*i].ends_with(['.', '\'', '«']));
        self.kind = key.map_or("?", |k| k.1).into();
        let head = &own[..key.map_or(own.len(), |k| k.0)];
        let harmless = |a: &str| {
            let a = a.trim();
            starts_with_word(a, &["nolint", "inherit_doc", "deprecated"]) || matches!(a, "expose" | "no_expose" | "irreducible" | "reducible")
        };
        let attributes = head.split("@[").skip(1).flat_map(|a| a.split(']').next().unwrap_or("").split(',')).filter(|a| !harmless(a));
        let attributes: Vec<_> = attributes.map(|a| a.trim().trim_start_matches("local ").trim_start_matches("scoped ").trim_start()).collect();
        self.attributes = attributes.join(", ");
        if let Some(outside) = outside {
            const NAMED_ONLY: [&str; 7] = ["simp", "reassoc", "elementwise", "norm_cast", "push_cast", "nolint", "inherit_doc"];
            self.simp = attributes.iter().any(|a| starts_with_word(a, &["simp", "reassoc", "elementwise", "norm_cast", "push_cast"]));
            self.last_outside = self.names.iter().any(|n| outside.has_last(n));
            self.alike = !self.names.iter().any(|n| outside.spells(n)) && !outside.frozen(own, self.hidden);
            self.keep = if self.names.iter().any(|n| outside.uses(n)) {
                Some(Keep::Outside)
            } else if self.instance || self.kind == "instance" {
                Some(Keep::Instance)
            } else if outside.frozen(own, self.hidden) {
                Some(Keep::Frozen)
            } else if self.quiet {
                Some(Keep::Definitional)
            } else if self.kind == "?" && self.local {
                None // used where its symbol stands
            } else if matches!(self.kind.as_str(), "?" | "opaque" | "axiom" | "example") {
                Some(Keep::Kind(self.kind.clone()))
            } else {
                (!attributes.iter().all(|a| starts_with_word(a, &NAMED_ONLY))).then_some(Keep::Attribute)
            };
            return;
        }
        self.keep = if protect.contains(&self.module) {
            Some(Keep::Protected)
        } else if self.instance || self.kind == "instance" {
            Some(Keep::Instance)
        } else if !matches!(self.kind.as_str(), "theorem" | "lemma" | "def" | "abbrev") {
            Some(Keep::Kind(self.kind.clone()))
        } else if !attributes.is_empty() {
            self.simp = self.kind != "def" && self.kind != "abbrev" && attributes.iter().all(|a| starts_with_word(a, &["simp"]));
            Some(Keep::Attribute)
        } else {
            None
        }
    }
}

/// The symbol of a `local notation` or macro: the longest piece between quotes in front of `=>`.
fn local_atom(own: &str) -> Option<&str> {
    let head = own.split("=>").next().filter(|h| starts_with_word(h, &["local"]) && !h.contains('\\'))?;
    head.split('"').skip(1).step_by(2).map(str::trim).filter(|a| !a.is_empty()).max_by_key(|a| a.len())
}

/// Each `example`, until the next line that begins at the margin.
fn examples(code: &str) -> Vec<std::ops::Range<usize>> {
    let (mut out, mut at) = (Vec::<std::ops::Range<usize>>::new(), 0);
    let mut inside = false;
    for l in code.split_inclusive('\n') {
        if !l.starts_with([' ', '\t', '\n']) {
            inside = words(l).any(|w| w.1 == "example");
            if inside {
                out.push(at..at);
            }
        }
        at += l.len();
        if let Some(o) = out.last_mut().filter(|_| inside) {
            o.end = at;
        }
    }
    out
}

/// What a name in the text can mean, where Lean does not say it: which namespaces stand open or were opened above a place.
struct Around<'a> {
    /// First byte of a line, the namespace from there on.
    inside: Vec<(usize, String)>,
    /// First byte of an `open`, the names in it.
    opened: Vec<(usize, BTreeSet<&'a str>)>,
}

impl Around<'_> {
    fn read(code: &str) -> Around<'_> {
        let (mut stack, mut out, mut at, mut open) = (Vec::<String>::new(), Around { inside: vec![(0, String::new())], opened: vec![] }, 0, false);
        for l in code.split_inclusive('\n') {
            if let Some((kind, name)) = opener(l) {
                stack.push(if kind == "namespace" { name.into() } else { String::new() });
            } else if starts_with_word(l, &["end"]) {
                stack.pop();
            }
            if opener(l).is_some() || starts_with_word(l, &["end"]) {
                out.inside.push((at, stack.iter().filter(|s| !s.is_empty()).cloned().collect::<Vec<_>>().join(".")));
            }
            open = words(l).any(|w| matches!(w.1, "open" | "p2m_open" | "p2m_open_scoped")) || open && l.starts_with([' ', '\t']);
            if open {
                out.opened.push((at, tokens(l).collect()));
            }
            at += l.len();
        }
        out
    }

    /// The namespace around a place.
    fn space(&self, place: usize) -> &str {
        self.inside.iter().rev().find(|x| x.0 <= place).map_or("", |x| &x.1)
    }

    /// Can `written` at this place be the declaration `name`?
    fn means(&self, place: usize, written: &str, name: &str) -> bool {
        let Some(space) = name.strip_suffix(written).map(|s| s.trim_end_matches('.')) else { return false };
        space.is_empty() || prefixes(self.space(place)).any(|p| p == space) || self.opened.iter().any(|o| o.0 <= place && o.1.iter().any(|t| ends(space, t)))
    }
}

/// The other names that the commands of a text give to declarations.
pub fn second_names(text: &str, out: &mut Second) {
    if !["export", "p2m_alias"].iter().any(|c| text.contains(c)) {
        return;
    }
    let code = blank(text);
    let around = Around::read(&code);
    let join = |a: &str, b: &str| if a.is_empty() { b.to_string() } else { format!("{a}.{b}") };
    let mut give = |old: String, new: String| if old != new { out.entry(old).or_default().insert(new); };
    for (at, w) in words(&code) {
        let (space, mut quoted) = (around.space(at), text[at..].split('"'));
        let mut pair = || Some((quoted.nth(1)?, quoted.nth(1)?));
        match w {
            "p2m_export" => pair().into_iter().for_each(|(ns, list)| list.split_whitespace().for_each(|n| give(join(ns, n), join(space, n)))),
            "p2m_export_all" => pair().into_iter().for_each(|(ns, short)| give(join(ns, short) + ".", join(space, short) + ".")),
            "p2m_alias" => pair().into_iter().for_each(|(new, old)| give(old.into(), new.into())),
            "export" => {
                let Some((ns, list)) = code[at + w.len()..].split_once('(').and_then(|(ns, r)| Some((ns.trim(), r.split_once(')')?.0))) else { continue };
                // which of these it is, the text does not say
                for around in prefixes(space).chain([""]) {
                    list.split_whitespace().for_each(|n| give(join(&join(around, ns), n), join(space, n)));
                }
            }
            _ => {}
        }
    }
}

impl Blocks {
    pub fn read(tree: &Tree) -> Res<Blocks> {
        let (facts, modules) = (tree.facts()?, tree.modules());
        let texts: BTreeMap<&String, String> = modules.iter().map(|(m, p)| Ok((m, tree.read(p)?))).collect::<Res<_>>()?;
        let others = tree.config.direct.as_ref().map(|d| {
            let compiled = facts.iter().filter(|f| !f.1.is_empty()).map(|f| f.0.as_str()).collect();
            let mut second = Second::new();
            texts.values().for_each(|t| second_names(t, &mut second));
            Outside::read(&tree.state, d, &compiled, &facts.values().flatten().map(|f| f.n.as_str()).collect::<Vec<_>>(), second)
        });
        let others = others.transpose()?;
        let (mut all, mut at, mut owner) = (Vec::<Block>::new(), BTreeMap::new(), HashMap::<String, usize>::new());
        for (m, consts) in &facts {
            let (first, places) = (all.len(), Places::new(&texts[m]));
            let mut ranged: Vec<_> = consts.iter().filter_map(|c| c.r.map(|r| (places.chars(r[0], r[1]), places.chars(r[2], r[3]), c))).collect();
            ranged.sort_by_key(|x| (x.0, std::cmp::Reverse(x.1)));
            for (start, end, c) in ranged {
                if all.len() == first || end > all[all.len() - 1].end {
                    all.push(Block { module: m.clone(), file: modules[m].clone(), start, end, ..Default::default() });
                } // else: a field, a constructor, a `where` function
                let k = all.len() - 1;
                all[k].names.insert(c.n.clone());
                all[k].instance |= c.i;
                all[k].quiet |= c.d;
                owner.insert(c.n.clone(), k);
            }
            at.insert(m, first..all.len());
        }
        // The block that owns a constant: its own, or that of the longest beginning of its name.
        let find = |name: &str| prefixes(name).chain(prefixes(public(name))).find_map(|n| owner.get(n)).copied();
        let hidden = |n: &String| n.starts_with("_private.") || n.rsplit_once('.').is_some_and(|(space, _)| !owner.contains_key(space) && others.as_ref().is_some_and(|o| !o.opens(space)));
        for b in &mut all {
            b.hidden = b.names.iter().all(hidden);
        }
        let roots = all.len();
        all.push(Block::default());
        for c in facts.values().flatten() {
            let b = find(&c.n).unwrap_or(roots);
            all[b].uses.extend(c.u.iter().filter_map(|u| find(u)).filter(|u| *u != b));
        }
        let mut shown = BTreeSet::<usize>::new(); // what an `example` names
        for (m, mine) in &at {
            let places = Places::new(&texts[m]);
            let examples = if others.is_some() { examples(&blank(&texts[m])) } else { vec![] };
            let minus = if others.is_some() { minus_words(&blank(&texts[m])) } else { vec![] };
            for r in tree.references(m)? {
                // without Lake a file calls itself by its whole path
                let own = r.module.ends_with(&format!(".{m}"));
                let ours = own || tree.config.libs.iter().any(|l| r.module.split('.').next() == Some(l));
                let Some(target) = Some(r.name.as_str()).filter(|_| ours).and_then(find) else { continue };
                for u in r.usages {
                    let place = places.utf16(u[0], u[1]);
                    if let Some(w) = minus.iter().find(|w| w.start == place) {
                        all[target].words.push(Word { file: modules[*m].clone(), start: w.start, end: w.end });
                        continue;
                    }
                    let k = mine.start + all[mine.clone()].partition_point(|b| b.start <= place);
                    let user = if k > mine.start && place <= all[k - 1].end { k - 1 } else { roots };
                    if user == roots && examples.iter().any(|e| e.contains(&place)) {
                        shown.insert(target);
                    }
                    if user != target {
                        all[user].text_uses.insert(target);
                        if others.is_some() {
                            all[target].named.push((Word { file: modules[*m].clone(), start: place, end: places.utf16(u[2], u[3]) }, user));
                        }
                    }
                }
            }
        }
        // Names between the declarations that Lean does not resolve: in `notation`, `macro_rules`, `attribute`, ...
        let mut last = HashMap::<&str, Vec<(&str, usize)>>::new();
        for (n, &b) in &owner {
            let n = public(n);
            last.entry(n.rsplit('.').next().unwrap_or(n)).or_default().push((n, b));
        }
        let mut named = vec![];
        let imports = if others.is_some() { tree.imports()? } else { BTreeMap::new() };
        let of = |t: &str| last.get(t.rsplit('.').next().unwrap_or(t)).into_iter().flatten().filter(|x| ends(x.0, t)).map(|x| x.1).collect::<Vec<_>>();
        for (m, mine) in &at {
            let mut code = blank(&texts[m]);
            let whole = code.clone();
            let around = Around::read(&whole);
            let mut above = BTreeSet::from([m.as_str()]);
            let mut todo = vec![m.as_str()];
            while let Some(m) = todo.pop() {
                todo.extend(imports.get(m).into_iter().flatten().map(String::as_str).filter(|i| above.insert(i)));
            }
            // the blocks that a word at a place can mean; in a small project without `direct`, all with this ending
            let means = |all: &[Block], place: usize, t: &str| of(t.trim_start_matches("_root_.")).into_iter().filter(|&b| others.is_none() || above.contains(all[b].module.as_str())
                && all[b].names.iter().any(|n| around.means(place, t.trim_start_matches("_root_."), public(n)) && (!n.starts_with("_private.") || all[b].module.as_str() == m.as_str()))).collect::<BTreeSet<_>>();
            if others.is_some() {
                for w in minus_words(&code).into_iter().rev() {
                    code.replace_range(w.clone(), &" ".repeat(w.len()));
                }
            }
            let (mut outside, mut i) = (String::new(), 0);
            for b in &mut all[mine.clone()] {
                b.local = local_atom(&texts[m][b.start..b.end]).is_some();
                b.classify(&code, &tree.config.protect, others.as_ref());
                if b.kind != "?" || others.is_some() {
                    outside += code.get(i..b.start).unwrap_or("");
                    outside.push('\n');
                    i = i.max(b.end);
                }
            }
            outside += &code[i..];
            if others.is_some() {
                // here with every byte at its place
                outside = code.clone();
                all[mine.clone()].iter().rev().for_each(|b| outside.replace_range(b.start..b.end, &code[b.start..b.end].chars().map(|c| if c == '\n' { "\n".into() } else { " ".repeat(c.len_utf8()) }).collect::<String>()));
            }
            let syntax: Vec<usize> = mine.clone().filter(|&k| others.is_some() && all[k].kind == "?").collect();
            for k in syntax {
                // what a notation names is used by it, and it is used where its symbol stands
                let (own, mut users) = (all[k].start..all[k].end, BTreeSet::new());
                for t in tokens(&code[own.clone()]) {
                    let place = t.as_ptr() as usize - code.as_ptr() as usize;
                    let found: Vec<usize> = means(&all, place, t).into_iter().filter(|b| *b != k).collect();
                    for &b in &found {
                        all[k].text_uses.insert(b);
                        if found.len() > 1 {
                            all[b].in_syntax = true; // which one it is, the text does not say
                        } else if !all[b].named.iter().any(|(w, _)| w.file == modules[*m] && (w.start..w.end).contains(&place)) {
                            all[b].named.push((Word { file: modules[*m].clone(), start: place, end: place + t.len() }, k));
                        }
                    }
                }
                if let Some(atom) = local_atom(&texts[m][own.clone()]).filter(|_| all[k].keep.is_none()) {
                    let edge = |a: Option<char>, b: Option<char>| a.is_some_and(is_word) && b.is_some_and(is_word);
                    for (p, _) in code.match_indices(atom).filter(|x| !own.contains(&x.0)) {
                        if edge(code[..p].chars().next_back(), atom.chars().next()) || edge(atom.chars().next_back(), code[p + atom.len()..].chars().next()) {
                            continue;
                        }
                        let u = mine.start + all[mine.clone()].partition_point(|b| b.start <= p);
                        users.insert(if u > mine.start && p <= all[u - 1].end { u - 1 } else { roots });
                    }
                }
                users.into_iter().for_each(|u| _ = all[u].text_uses.insert(k));
            }
            let mut settled = false; // Lean says itself what these name
            for line in outside.lines() {
                if others.is_some() && !line.starts_with([' ', '\t']) && !line.is_empty() {
                    settled = starts_with_word(line, &["variable", "universe", "include", "omit"]) || starts_with_word(line, &["open"]) && !line.contains('(');
                }
                if settled {
                    continue;
                }
                let l = line.trim_start().trim_start_matches("public ").trim_start_matches("meta ");
                if starts_with_word(l, &["import", "section", "namespace", "end"]) || opener(line).is_some() {
                    continue;
                }
                let exact = starts_with_word(l, &["attribute"]); // here Lean does say which declaration is meant
                for t in tokens(line) {
                    if others.is_some() {
                        let place = t.as_ptr() as usize - outside.as_ptr() as usize;
                        let found = means(&all, place, t);
                        for &b in &found {
                            let known = all[b].named.iter().any(|(w, _)| w.file == modules[*m] && (w.start..w.end).contains(&place));
                            if found.len() > 1 && !known {
                                named.push((b, exact)); // which one it is, the text does not say
                            } else if !known {
                                all[b].named.push((Word { file: modules[*m].clone(), start: place, end: place + t.len() }, roots));
                            }
                            all[roots].text_uses.insert(b);
                        }
                        continue;
                    }
                    named.extend(last.get(t.rsplit('.').next().unwrap_or(t)).into_iter().flatten().filter(|x| ends(x.0, t)).map(|x| (x.1, exact)));
                }
            }
        }
        for (b, exact) in named {
            all[b].keep.get_or_insert(Keep::Named);
            all[b].simp &= exact; // then a use that counts, if it is this one
        }
        for i in 0..roots {
            if all[i].simp && all[i].uses.iter().any(|u| shown.contains(u)) {
                all[i].keep.get_or_insert(Keep::Example);
            }
        }
        let kept = (0..all.len()).filter(|&i| i == roots || all[i].keep.is_some()).collect();
        let mut dead = unreached(kept, all.len(), |i| all[i].uses.iter().chain(&all[i].text_uses));
        for (b, d) in all.iter().zip(&mut dead) {
            *d |= b.public_names().iter().any(|n| tree.config.force.iter().any(|f| f == n));
        }
        let used: BTreeSet<usize> = all.iter().zip(&dead).filter(|x| !x.1).flat_map(|x| x.0.uses.iter().chain(&x.0.text_uses).copied()).collect();
        used.into_iter().for_each(|i| all[i].used = true);
        let (mut exports, mut aliases) = (vec![], vec![]);
        for m in at.keys().filter(|_| others.is_some()) {
            let word = |r: &std::ops::Range<usize>| Word { file: modules[*m].clone(), start: r.start, end: r.end };
            // as these commands look: the name itself or the private one of this file
            let private: HashMap<&str, usize> = facts[*m].iter().filter(|c| c.n.starts_with("_private.")).filter_map(|c| Some((public(&c.n), *owner.get(&c.n)?))).collect();
            let named = |n: &str| private.get(n).or_else(|| owner.get(n)).copied(); // both: the other one stands in a file that is not seen here
            let list = |(ns, words): (&str, Vec<_>)| words.iter().map(|w| (word(w), named(&format!("{ns}.{}", &texts[*m][w.clone()])))).collect();
            exports.extend(exported(&texts[*m]).into_iter().map(list));
            aliases.extend(aliased(&texts[*m]).into_iter().filter_map(|(n, line)| Some((word(&line), named(n)?))));
        }
        exports.iter().flatten().filter_map(|x: &(Word, Option<usize>)| x.1).chain(aliases.iter().map(|x| x.1)).for_each(|b| all[b].alike = false);
        Ok(Blocks { all, dead, exports, aliases })
    }

    /// Not reached if unused `@[simp]` lemmas are no longer kept.
    pub fn dead_with_simp(&self) -> Vec<bool> {
        let kept = (0..self.all.len()).filter(|&i| i + 1 == self.all.len() || self.all[i].keep.is_some() && !self.all[i].simp).collect();
        let dead = unreached(kept, self.all.len(), |i| self.all[i].uses.iter().chain(&self.all[i].text_uses));
        dead.iter().zip(&self.dead).map(|(a, b)| *a || *b).collect()
    }

    /// The block around a place.
    pub fn around(&self, file: &str, place: usize) -> Option<&Block> {
        self.all.iter().find(|b| b.file == file && b.start <= place && place < b.end)
    }
}
