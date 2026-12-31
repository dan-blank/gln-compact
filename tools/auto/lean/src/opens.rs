//! `open` of a namespace that is gone. Lean knows a namespace when a declaration or a `namespace` command of it is imported; when the last
//! one goes, `open X` is an error everywhere. Here the name leaves the command, and the command goes with its last name.
//! Read from the text: which names a file gives, and which ones its `open` lines want.
use crate::{listed::Imports, outside::{Whole, in_parts}, text::{blank, is_word, opener, starts_with_word, tokens}, tree::Direct};
use auto_general::Res;
use serde::{Deserialize, Serialize};
use std::{collections::{BTreeMap, BTreeSet, HashMap, HashSet}, fs, ops::Range, sync::OnceLock};

const QUOTED: [&str; 6] = ["p2m_open", "p2m_open_scoped", "p2m_reactivate", "p2m_export", "p2m_export_all", "p2m_alias"];

/// One `open`, `export` or `p2m_...` command.
pub struct Command<'a> {
    pub word: &'a str,
    /// From the word to the last name, or to `in`.
    pub at: Range<usize>,
    /// Each with its place; those of a command in quotes without the quotes.
    pub parts: Vec<(usize, &'a str)>,
    pub within: bool,
    quoted: bool,
}

fn parts(code: &str) -> impl Iterator<Item = (usize, &str)> {
    let mut at = 0;
    std::iter::from_fn(move || {
        let from = at + code[at..].find(|c: char| !c.is_whitespace())?;
        let one = |c: char| "(),→".contains(c);
        let first = code[from..].chars().next()?;
        at = if one(first) { from + first.len_utf8() } else { code[from..].find(|c: char| c.is_whitespace() || one(c)).map_or(code.len(), |i| from + i) };
        Some((from, &code[from..at]))
    })
}

pub fn commands<'a>(text: &'a str, code: &'a str) -> Vec<Command<'a>> {
    const NEXT: [&str; 12] = ["theorem", "lemma", "def", "variable", "noncomputable", "section", "namespace", "set_option", "private", "open", "instance", "abbrev"];
    let mut out = vec![];
    let mut begin = 0;
    for line in code.split_inclusive('\n') {
        let line_at = begin;
        begin += line.len();
        let mut done = 0;
        for (i, word) in crate::text::words(line) {
            let before = line[..i].trim();
            let first = before.is_empty() || ["in", "by", "(", "=>", ":=", "·"].iter().any(|e| before.ends_with(e)) && !before.ends_with(|c: char| c == '.');
            if i < done || !first || !line[i + word.len()..].starts_with([' ', '\n']) {
                continue;
            }
            let (from, behind) = (line_at + i, line_at + i + word.len());
            if QUOTED.contains(&word) {
                let rest = &text[behind..line_at + line.trim_end_matches('\n').len()];
                let marks: Vec<usize> = rest.match_indices('"').map(|m| behind + m.0).collect();
                let count = if word.starts_with("p2m_export") || word == "p2m_alias" { 4 } else { 2 };
                if !rest.trim_start().starts_with('"') || marks.len() < count {
                    continue;
                }
                let mut end = marks[count - 1] + 1;
                let within = code[end..].trim_start().starts_with("in") && !code[end..].trim_start()[2..].starts_with(is_word);
                if within {
                    end += code[end..].find("in").unwrap_or(0) + 2;
                }
                let words = marks[..count].chunks(2).flat_map(|m| parts(&text[m[0] + 1..m[1]]).map(move |(k, w)| (m[0] + 1 + k, w))).collect();
                out.push(Command { word, at: from..end, parts: words, within, quoted: true });
                done = end - line_at;
            } else if matches!(word, "open" | "export") {
                let (mut mine, mut end, mut within, mut depth) = (vec![], behind, false, 0);
                for (k, w) in parts(&code[behind..]) {
                    let k = behind + k;
                    let start = code[..k].rfind('\n').map_or(0, |n| n + 1);
                    if code[end..k].contains('\n') && k - start <= from - line_at || NEXT.contains(&w) {
                        break;
                    }
                    if w == "in" {
                        (end, within) = (k + 2, true);
                        break;
                    }
                    let closed = depth == 0 && mine.last().is_some_and(|x: &(usize, &str)| x.1 == ")");
                    if closed || !w.starts_with(|c: char| c.is_alphabetic() || "_«(),→".contains(c)) || mine.is_empty() && w == "(" {
                        break;
                    }
                    depth = match w { "(" => depth + 1, ")" => depth - 1, _ => depth };
                    mine.push((k, w));
                    end = k + w.len();
                }
                if !mine.is_empty() {
                    out.push(Command { word, at: from..end, parts: mine, within, quoted: false });
                    done = end - line_at;
                }
            }
        }
    }
    out
}

/// A name as it is looked for: without `_root_.`, and without what a `p2m_open` hides.
pub fn plain(name: &str) -> &str {
    name.split('~').next().unwrap_or(name).trim_start_matches("_root_.")
}

impl Command<'_> {
    /// What stays of it, as numbers of `parts`; and every name that it asks for with the parts that go with it. `dead` gets the name of a
    /// declaration (in brackets, `hiding`, `renaming`) with `=` in front, a namespace without. With `:` in front the full name of a word of `p2m_export`
    /// or `p2m_alias`: these are only told, they go with their declarations (listed.rs).
    fn left(&self, dead: &mut dyn FnMut(&str) -> bool) -> Vec<usize> {
        let word = |i: usize| self.parts[i].1;
        let all = 0..self.parts.len();
        match self.word {
            "p2m_export_all" => return if self.parts.len() == 2 && dead(&format!("{}.{}", word(0), word(1))) { vec![] } else { all.collect() },
            "p2m_export" => {
                (1..self.parts.len()).for_each(|i| _ = dead(&format!(":{}.{}", word(0), word(i))));
                return if self.parts.first().is_some_and(|p| dead(p.1)) { vec![] } else { all.collect() };
            }
            "p2m_alias" => {
                self.parts.get(1).into_iter().for_each(|p| _ = dead(&format!(":{}", p.1)));
                return all.collect();
            }
            _ => {}
        }
        let Some(split) = all.clone().find(|&i| matches!(word(i), "(" | "hiding" | "renaming")).filter(|_| !self.quoted) else {
            let left: Vec<usize> = all.filter(|&i| word(i) == "scoped" && i == 0 && !self.quoted || !dead(plain(word(i)))).collect();
            return if left.iter().all(|&i| word(i) == "scoped" && !self.quoted) { vec![] } else { left };
        };
        let space = plain(word(split - 1));
        if dead(space) {
            return vec![];
        }
        let groups: Vec<Vec<usize>> = match word(split) {
            "renaming" => (split + 1..self.parts.len()).collect::<Vec<_>>().split(|&i| word(i) == ",").map(<[usize]>::to_vec).collect(),
            _ => (split + 1..self.parts.len()).filter(|&i| word(i) != ")").map(|i| vec![i]).collect(),
        };
        let stay: Vec<&Vec<usize>> = groups.iter().filter(|g| g.first().is_some_and(|&i| !dead(&format!("={space}.{}", word(i))))).collect();
        if stay.is_empty() {
            return if word(split) == "hiding" { (0..split).collect() } else { vec![] };
        }
        let mut left: Vec<usize> = (0..=split).collect();
        for (n, g) in stay.iter().enumerate() {
            if n > 0 && word(split) == "renaming" {
                left.push(g[0] - 1); // the comma
            }
            left.extend(g.iter());
        }
        left.extend(all.filter(|&i| i > split && word(i) == ")"));
        left
    }
}

/// The names that the commands of a text ask for: `X`, and `X.a` for `open X (a)`.
pub fn wanted(text: &str) -> Vec<String> {
    asked(text).into_iter().map(|n| bare(&n).to_string()).collect()
}

/// Without the sign of a declaration.
pub fn bare(name: &str) -> &str {
    name.strip_prefix('=').unwrap_or(name)
}

/// The same with the sign: `X`, `=X.a`.
pub fn asked(text: &str) -> Vec<String> {
    all_asked(text).into_iter().map(|x| x.1).filter(|n| !n.starts_with(':')).collect()
}

/// Also the words of `p2m_export` and `p2m_alias`; with the place of the command.
pub fn all_asked(text: &str) -> Vec<(usize, String)> {
    let (code, mut out) = (blank(text), vec![]);
    for c in commands(text, &code) {
        c.left(&mut |n| {
            out.push((c.at.start, n.to_string()));
            false
        });
    }
    out
}

/// The names that the text exports from this namespace.
pub fn exported(text: &str, space: &str) -> HashSet<String> {
    let code = blank(text);
    let of = |c: &Command| matches!(c.word, "p2m_export" | "export") && c.parts.first().is_some_and(|p| plain(p.1) == space);
    commands(text, &code).into_iter().filter(of).flat_map(|c| c.parts.into_iter().skip(1).map(|p| p.1.to_string())).collect()
}

/// The text without the names that are dead; `dead` gets the place of the command too. None: there are none.
pub fn without(text: &str, dead: impl Fn(usize, &str) -> bool) -> Option<String> {
    without_in(text, &QUOTED, dead)
}

/// The same, in the commands that open for the text itself: an `export` stays.
pub fn closed(text: &str, name: &str) -> Option<String> {
    without_in(text, &["p2m_open"], |_, n| bare(n) == name)
}

fn without_in(text: &str, quoted: &[&str], dead: impl Fn(usize, &str) -> bool) -> Option<String> {
    let code = blank(text);
    let mut out = text.to_string();
    for c in commands(text, &code).into_iter().rev().filter(|c| if c.quoted { quoted.contains(&c.word) } else { c.word == "open" || quoted.len() > 1 }) {
        let left = c.left(&mut |n| dead(c.at.start, n));
        if left.len() == c.parts.len() || !c.quoted && text[c.at.clone()] != code[c.at.clone()] {
            continue; // all stay, or a comment stands between the names
        }
        let line = code[..c.at.start].rfind('\n').map_or(0, |n| n + 1);
        if left.is_empty() {
            let rest = code[c.at.end..].find('\n').map_or(code.len(), |n| c.at.end + n + 1);
            let (alone, last) = (code[line..c.at.start].trim().is_empty(), code[c.at.end..rest].trim().is_empty());
            let (mut a, mut b) = match (alone, last) {
                (true, true) => (line, rest),
                (_, false) if c.within => (c.at.start, c.at.end + code[c.at.end..].find(|x: char| !x.is_whitespace()).unwrap_or(0)),
                (false, true) if c.within => (line + text[line..c.at.start].trim_end().len(), c.at.end),
                _ => continue,
            };
            if alone && last && !c.within && (a == 0 || text[..a].ends_with("\n\n")) {
                b += text[b..].len() - text[b..].trim_start_matches('\n').len();
            }
            a = a.min(b);
            out.replace_range(a..b, "");
        } else if c.quoted {
            let (a, b) = (c.parts[0].0, c.parts.last().map_or(0, |p| p.0 + p.1.len()));
            out.replace_range(a..b, &left.iter().map(|&i| c.parts[i].1).collect::<Vec<_>>().join(" "));
        } else {
            let (mut new, mut fresh) = (c.word.to_string(), None);
            for (i, (at, w)) in c.parts.iter().enumerate() {
                let gap = &code[if i == 0 { c.at.start + c.word.len() } else { c.parts[i - 1].0 + c.parts[i - 1].1.len() }..*at];
                if gap.contains('\n') {
                    fresh = Some(gap);
                }
                if left.contains(&i) {
                    let near = new.ends_with('(') || matches!(*w, ")" | ",");
                    new += fresh.take().filter(|_| new != c.word).unwrap_or(if near { "" } else { " " });
                    new += w;
                }
            }
            out.replace_range(c.at.start..c.at.end, &(new + if c.within { " in" } else { "" }));
        }
    }
    (out != text).then_some(out)
}

/// The full names of a text: of its declarations, of its `namespace` commands, and what stands before a dot in one of them. More rather than less.
pub fn names(text: &str) -> HashSet<String> {
    read(text).names
}

/// What a text gives to the files that import it, so nothing private: every name with `=` in front, those of declarations also with `:`, and
/// those that are namespaces (also by a private name) without a sign.
pub fn given(text: &str) -> HashSet<String> {
    let g = read(text);
    let exact = g.exact.iter().filter(|n| !g.private.contains(*n)).map(|n| format!(":{n}"));
    exact.chain(g.names.iter().filter(|n| !g.private.contains(*n)).map(|n| format!("={n}"))).chain(g.spaces.iter().cloned()).collect()
}

/// The name, and its ends behind each dot; the sign stays in front.
pub fn ends_of(name: &str) -> impl Iterator<Item = String> {
    let (sign, name) = name.split_at(name.starts_with(['=', ':']) as usize);
    std::iter::successors(Some(name), |n| n.split_once('.').map(|x| x.1)).map(move |n| format!("{sign}{n}"))
}

/// What a text has given up to a line, and the namespaces and sections around it.
#[derive(Default)]
pub struct Given {
    stack: Vec<Option<String>>,
    pub names: HashSet<String>,
    /// Those that are namespaces for Lean: `theorem A.b` makes A, not A.b; a structure, class or inductive makes its own name too.
    spaces: HashSet<String>,
    /// Full names of declarations only, and those of private ones.
    pub exact: HashSet<String>,
    pub private: HashSet<String>,
    /// The full names of the declarations in the order of the text.
    pub new: Vec<String>,
}

fn read(text: &str) -> Given {
    let (code, mut given) = (blank(text), Given::default());
    code.lines().zip(text.lines()).for_each(|(line, raw)| given.line(line, raw));
    given
}

impl Given {
    pub fn around(&self) -> String {
        self.stack.iter().flatten().map(String::as_str).collect::<Vec<_>>().join(".")
    }

    /// `top`: the name is a full one.
    fn add(&mut self, top: bool, name: &str, own: bool) -> String {
        let name = name.trim_matches('.');
        let full = name.strip_prefix("_root_.").map_or_else(|| self.stack.iter().flatten().filter(|_| !top).map(String::as_str).chain(Some(name).filter(|n| !n.is_empty())).collect::<Vec<_>>().join("."), String::from);
        crate::text::prefixes(&full).for_each(|p| {
            if !self.names.contains(p) { _ = self.names.insert(p.to_string()) }
            if (own || p.len() < full.len()) && !self.spaces.contains(p) { _ = self.spaces.insert(p.to_string()) }
        });
        full
    }

    /// The next line, without comments and as it is.
    pub fn line(&mut self, line: &str, raw: &str) {
        const KINDS: [&str; 14] = ["theorem", "lemma", "def", "abbrev", "instance", "structure", "class", "inductive", "opaque", "axiom", "alias", "irreducible_def", "initialize", "elab"];
        const BEFORE: [&str; 11] = ["private", "protected", "public", "noncomputable", "nonrec", "unsafe", "partial", "scoped", "meta", "local", "coinductive"];
        const SPACES: [&str; 4] = ["structure", "class", "inductive", "coinductive"];
        let l = line.trim();
        if let Some((kind, name)) = opener(line) {
            let space = kind == "namespace";
            self.stack.extend(name.split('.').map(|p| Some(p.to_string()).filter(|_| space)));
            if space {
                self.add(false, "", true);
            }
            return;
        }
        if l == "mutual" {
            self.stack.push(None);
        } else if starts_with_word(l, &["end"]) && line.starts_with("end") {
            self.stack.truncate(self.stack.len().saturating_sub(l[3..].trim().split('.').count()));
        }
        if let Some(i) = l.find("to_additive") {
            tokens(&l[i + 11..]).filter(|t| t.contains('.')).for_each(|t| {
                for top in [true, false] {
                    let full = self.add(top, t, false);
                    self.new.push(full.clone());
                    self.exact.insert(full);
                }
            });
        }
        l.match_indices("scoped[").filter_map(|(i, w)| l[i + w.len()..].split_once(']')).for_each(|x| _ = self.add(true, x.0.trim(), true));
        // behind attributes, also when these began on a line above
        let mut rest = l;
        while let Some(i) = rest.find(']').filter(|i| rest.starts_with("@[") || line.starts_with(' ') && KINDS.iter().chain(&BEFORE).any(|k| starts_with_word(rest[i + 1..].trim_start(), &[k]))) {
            rest = rest[i + 1..].trim_start();
        }
        let (mut own, mut private) = (l.starts_with("coinductive"), false);
        loop {
            let word = rest.split(|c| !is_word(c)).next().unwrap_or("");
            let behind = rest[word.len()..].trim_start();
            if BEFORE.contains(&word) {
                private |= word == "private";
                rest = behind;
            } else if KINDS.contains(&word) {
                rest = behind;
                own |= SPACES.contains(&word);
                let next = rest.split(|c| !is_word(c)).next().unwrap_or("");
                if KINDS.contains(&next) {
                    continue; // class inductive
                }
                if rest.starts_with(|c: char| c.is_alphabetic() || "_«".contains(c)) {
                    tokens(rest).next().into_iter().for_each(|t| {
                        let full = self.add(false, t, own);
                        if private { _ = self.private.insert(full.clone()) }
                        self.new.push(full.clone());
                    self.exact.insert(full);
                    });
                }
                break;
            } else {
                break;
            }
        }
        raw.trim_start().strip_prefix("p2m_ns \"").and_then(|r| r.split('"').next()).into_iter().for_each(|n| _ = self.add(true, n, true));
    }
}

/// The names that no `open` finds, each with the place of its command and the namespace around it. As Lean looks (`resolveNamespace`): in the
/// namespaces around, the inner one first, and in all that is opened there; given by an import (`seen`: full name, a declaration with `=`) or by the
/// lines above. The commands in quotes have full names and are never an error: `some` tells whether any name ends so.
pub fn unknown(text: &str, seen: &dyn Fn(&str) -> bool, some: &dyn Fn(&str) -> bool) -> Vec<(usize, String, String)> {
    let code = blank(text);
    let mut commands = commands(text, &code).into_iter().peekable();
    // opened: how deep, only `in` the next command, the full name
    let (mut given, mut open, mut out, mut at, mut goes_on) = (Given::default(), Vec::<(usize, bool, String)>::new(), vec![], 0, false);
    for (line, raw) in code.split_inclusive('\n').zip(text.split_inclusive('\n')) {
        at += line.len();
        let fresh = !goes_on && line.starts_with(|c: char| !c.is_whitespace());
        open.retain(|o| o.0 <= given.stack.len() && !(fresh && o.1));
        while let Some(c) = commands.next_if(|c| c.at.start < at) {
            let (around, mut spaces) = (given.around(), vec![]);
            c.left(&mut |n| {
                let found = if let Some(name) = n.strip_prefix(':') {
                    given.exact.contains(name) || seen(n)
                } else if c.quoted {
                    if c.word == "p2m_open" { open.push((given.stack.len(), c.within, n.to_string())) }
                    some(n)
                } else if let Some(name) = n.strip_prefix('=') {
                    let last = &name[plain(c.parts.iter().take_while(|p| !matches!(p.1, "(" | "hiding" | "renaming")).last().map_or("", |p| p.1)).len()..];
                    spaces.iter().any(|s: &String| given.names.contains(&format!("{s}{last}")) || seen(&format!("={s}{last}")))
                } else {
                    let has = |n: &String| given.spaces.contains(n) || seen(n);
                    let root = c.parts.iter().any(|p| p.1.strip_prefix("_root_.") == Some(n));
                    let near = crate::text::prefixes(&around).filter(|p| !p.is_empty() && !root).map(|p| format!("{p}.{n}")).chain([n.to_string()]).find(has);
                    spaces = near.into_iter().chain(open.iter().filter(|_| !root).map(|o| format!("{}.{n}", o.2)).filter(has)).collect();
                    if c.word == "open" && c.parts[0].1 != "scoped" && !c.parts.iter().any(|p| matches!(p.1, "(" | "renaming")) {
                        spaces.iter().for_each(|s| if !open.iter().any(|o| o.2 == *s && !o.1) { open.push((given.stack.len(), c.within, s.clone())) });
                    }
                    !spaces.is_empty()
                };
                if !found { out.push((c.at.start, n.to_string(), around.clone())) }
                !found && !c.quoted && !n.starts_with(['=', ':']) // of a namespace that is not known nothing more is asked
            });
        }
        given.line(line.trim_end_matches('\n'), raw);
        if !line.trim().is_empty() {
            goes_on = line.trim_end().strip_suffix("in").is_some_and(|r| r.is_empty() || r.ends_with(char::is_whitespace));
        }
    }
    out
}

/// The other side of `unknown`: what the commands ask for and find, with the place of the command. Of a namespace that is not known nothing is
/// found: with X the word a of `open X (a)` means nothing either, though another X.a may stand.
fn found(text: &str, seen: &dyn Fn(&str) -> bool, some: &dyn Fn(&str) -> bool) -> Vec<(usize, String)> {
    let gone: HashSet<(usize, String)> = unknown(text, seen, some).into_iter().map(|x| (x.0, x.1)).collect();
    let of_gone = |at: usize, n: &str| n.strip_prefix('=').is_some_and(|n| gone.iter().any(|g| g.0 == at && n.strip_prefix(g.1.as_str()).is_some_and(|r| r.starts_with('.'))));
    all_asked(text).into_iter().filter(|x| !gone.contains(x) && !of_gone(x.0, &x.1)).collect()
}

/// What the text asks for and does not find now, though it was found before: these leave its commands. `was`, `now`: `seen` and `some` of `unknown`.
pub fn lost(old: &str, new: &str, was: [&dyn Fn(&str) -> bool; 2], now: [&dyn Fn(&str) -> bool; 2]) -> HashSet<(usize, String)> {
    let mut out = unknown(new, now[0], now[1]);
    if !out.is_empty() {
        let before: HashSet<(String, String)> = unknown(old, was[0], was[1]).into_iter().map(|x| (x.1, x.2)).collect();
        let asked: HashSet<String> = asked(old).into_iter().collect(); // what an edit wrote was never looked up: only the names of the old commands are known here
        out.retain(|x| asked.contains(&x.1) && !before.contains(&(x.1.clone(), x.2.clone()))); // else it comes from something that is not read here
    }
    out.into_iter().map(|x| (x.0, x.1)).collect()
}

/// A set of numbers of keys.
#[derive(Clone, Default)]
pub struct Bits(Vec<u64>);

impl Bits {
    pub fn put(&mut self, i: usize) {
        if self.0.len() <= i / 64 { self.0.resize(i / 64 + 1, 0) }
        self.0[i / 64] |= 1 << (i % 64);
    }

    pub fn has(&self, i: usize) -> bool {
        self.0.get(i / 64).is_some_and(|w| w >> (i % 64) & 1 == 1)
    }

    pub fn none(&self) -> bool {
        self.0.iter().all(|w| *w == 0)
    }

    pub fn join(&mut self, other: &Bits) {
        if self.0.len() < other.0.len() { self.0.resize(other.0.len(), 0) }
        self.0.iter_mut().zip(&other.0).for_each(|(a, b)| *a |= b);
    }
}

/// The full names that matter: what some `open` asks for is one of them, or the end of one behind a dot.
#[derive(Default)]
pub struct Keys {
    /// Asked for -> the full names that end so.
    ends: HashMap<String, Vec<u32>>,
    numbers: HashMap<String, u32>,
}

impl Keys {
    pub fn new<'a>(asked: impl Iterator<Item = &'a String>) -> Keys {
        Keys { ends: asked.map(|a| (a.clone(), vec![])).collect(), numbers: HashMap::new() }
    }

    /// The full names of a text that end in what somebody asks for.
    pub fn wanted(&self, text: &str) -> Vec<String> {
        given(text).into_iter().filter(|n| ends_of(n).any(|e| self.ends.contains_key(&e))).collect()
    }

    pub fn number(&mut self, name: String) -> u32 {
        if let Some(&k) = self.numbers.get(&name) {
            return k;
        }
        let k = self.numbers.len() as u32;
        ends_of(&name).for_each(|e| if let Some(v) = self.ends.get_mut(&e) { v.push(k) });
        self.numbers.insert(name, k);
        k
    }

    pub fn of(&self, text: &str) -> Vec<u32> {
        given(text).iter().filter_map(|n| self.numbers.get(n)).copied().collect()
    }

    pub fn has(&self, bits: &Bits, name: &str) -> bool {
        self.numbers.get(name).is_some_and(|&k| bits.has(k as usize))
    }

    /// Does a name in `bits` end so?
    pub fn some(&self, bits: &Bits, end: &str) -> bool {
        self.ends.get(end).is_some_and(|v| v.iter().any(|&k| bits.has(k as usize)))
    }
}

/// A name in an `open` of a file that Lean does not know any more, and the edits that were active then: it counts only with all of these.
#[derive(Serialize, Deserialize)]
pub struct Unknown {
    pub file: String,
    pub name: String,
    pub with: Vec<String>,
}

/// Does one of the commands stand on this line (from 1)?
pub fn at_line(text: &str, line: usize) -> bool {
    let code = blank(text);
    let number = |at: usize| text[..at].matches('\n').count() + 1;
    commands(text, &code).iter().any(|c| number(c.at.start) <= line && line <= number(c.at.end))
}

/// What the `open` commands of a run ask for, and which files give it, all before the run.
pub struct Spaces {
    keys: Keys,
    /// Module -> its text, if it asks for something.
    wants: BTreeMap<String, String>,
    own: HashMap<String, Vec<u32>>,
    /// Module that is not compiled -> given by files that are not in the tree.
    beyond: HashMap<String, Bits>,
    /// Given by Lean, Mathlib, ...: the full names and what is asked for of their ends; read when first asked for.
    others: OnceLock<HashSet<String>>,
    roots: Vec<String>,
}

pub fn below(top: &str, out: &mut Vec<String>) {
    for f in fs::read_dir(top).into_iter().flatten().flatten() {
        let (path, name) = (f.path().to_string_lossy().into_owned(), f.file_name().to_string_lossy().into_owned());
        if f.path().is_dir() {
            if !crate::text::apart(&path) { below(&path, out) }
        } else if name.ends_with(".lean") {
            out.push(path);
        }
    }
}

impl Spaces {
    pub fn read(d: &Direct, all: &BTreeMap<String, String>, light: &BTreeSet<String>, old: impl Fn(&str) -> Res<String> + Sync) -> Res<Spaces> {
        let modules: Vec<(&String, &String)> = all.iter().collect();
        let texts: Vec<(String, Vec<String>)> = in_parts(&modules, |x| {
            let text = old(x.1).map_err(|e| e.to_string())?;
            let wants = asked(&text);
            Ok((text, wants))
        })?;
        let mut keys = Keys::new(texts.iter().flat_map(|t| &t.1));
        let given = in_parts(&texts, |t| Ok(keys.wanted(&t.0)))?;
        let own = modules.iter().zip(given).map(|(x, g)| (x.0.clone(), g.into_iter().map(|n| keys.number(n)).collect())).collect();
        let mut beyond = HashMap::new();
        if !light.is_empty() {
            let (whole, tree): (Whole, HashSet<&String>) = (Whole::read(d)?, all.values().collect());
            for (m, f) in modules.iter().filter(|x| light.contains(x.1)) {
                let far: Vec<usize> = whole.index.get(*f).map(|&i| whole.below([i].into_iter())).into_iter().flatten().filter(|&i| !tree.contains(&whole.files[i])).collect();
                let mut bits = Bits::default();
                in_parts(&far, |&i| Ok(keys.wanted(&whole.text(&whole.files[i])?)))?.into_iter().flatten().for_each(|n| bits.put(keys.number(n) as usize));
                beyond.insert((*m).clone(), bits);
            }
        }
        let wants = modules.iter().zip(texts).filter(|(_, t)| !t.1.is_empty()).map(|(x, t)| (x.0.clone(), t.0)).collect();
        Ok(Spaces { keys, wants, own, beyond, others: OnceLock::new(), roots: Spaces::roots(d) })
    }

    /// Where the sources of Lean, Mathlib, ... are.
    fn roots(d: &Direct) -> Vec<String> {
        let mut roots: Vec<String> = d.packages.iter().filter_map(|p| p.strip_suffix("/.lake/build/lib/lean")).map(String::from).collect();
        roots.extend(d.lean.strip_suffix("/bin/lean").map(|p| format!("{p}/src/lean")));
        roots
    }

    /// For each of these modules, and all it imports, the keys that it and all it imports have in `of`.
    fn totals<'a>(&'a self, imports: &Imports, tops: &[&'a String], of: impl Fn(&str) -> &'a [u32]) -> HashMap<&'a String, Bits> {
        let mut out = HashMap::<&String, Bits>::new();
        for &top in tops {
            let mut todo = vec![(top, false)];
            while let Some((m, ready)) = todo.pop() {
                if out.contains_key(m) {
                    continue;
                }
                let near = || imports.get(m).into_iter().flatten().filter_map(|i| self.own.get_key_value(i)).map(|x| x.0);
                if ready {
                    let mut bits = Bits::default();
                    near().filter_map(|i| out.get(i)).for_each(|b| bits.join(b));
                    of(m).iter().for_each(|&k| bits.put(k as usize));
                    out.insert(m, bits);
                } else {
                    todo.push((m, true));
                    todo.extend(near().map(|i| (i, false)));
                }
            }
        }
        out
    }

    /// The names that leave the commands of every module, with the places of these: found before, and not now. `now`: the text of a module that is
    /// changed (None: it is not), empty if it goes. `here`: only these modules; all that they import must be among them.
    pub fn lost<'a>(&self, imports: &Imports, here: impl Fn(&String) -> bool, now: impl Fn(&str) -> Option<&'a str> + Sync) -> Res<HashMap<String, HashSet<(usize, String)>>> {
        let modules: Vec<&String> = self.own.keys().filter(|m| here(m)).collect();
        let changed: HashMap<&String, Vec<u32>> = in_parts(&modules, |&m| Ok(now(m).map(|t| (m, self.keys.of(t)))))?.into_iter().flatten().collect();
        let less: HashMap<&String, Vec<u32>> = changed.iter().map(|(m, new)| {
            let new: HashSet<&u32> = new.iter().collect();
            (*m, self.own[*m].iter().filter(|k| !new.contains(k)).copied().collect())
        }).collect();
        let less = self.totals(imports, &modules, |m| less.get(&m.to_string()).map_or(&[], |v| v));
        let has = self.totals(imports, &modules, |m| changed.get(&m.to_string()).unwrap_or(&self.own[m]));
        let wants: Vec<(&String, &String)> = self.wants.iter().filter(|(m, _)| here(m) && now(m).map_or(!less[m].none(), |t| !t.is_empty())).collect();
        let found = in_parts(&wants, |&(m, old)| {
            let beyond = self.beyond.get(m);
            let mut near = beyond.cloned().unwrap_or_default();
            imports.get(m).into_iter().flatten().filter_map(|i| has.get(i)).for_each(|b| near.join(b));
            let in_others = |n: &str| self.others().contains(n);
            let seen = |n: &str| self.keys.has(&near, n) || in_others(n);
            let some = |n: &str| self.keys.some(&has[m], n) || beyond.is_some_and(|b| self.keys.some(b, n)) || in_others(&format!("…{n}"));
            let mut before = near.clone();
            imports.get(m).into_iter().flatten().filter_map(|i| less.get(i)).for_each(|b| before.join(b));
            let was_seen = |n: &str| self.keys.has(&before, n) || in_others(n);
            let was_some = |n: &str| some(n) || self.keys.some(&less[m], n);
            Ok((m.clone(), lost(old, now(m).unwrap_or(old), [&was_seen, &was_some], [&seen, &some])))
        })?;
        Ok(found.into_iter().filter(|x| !x.1.is_empty()).collect())
    }

    fn others(&self) -> &HashSet<String> {
        self.others.get_or_init(|| {
            let mut files = vec![];
            self.roots.iter().for_each(|r| below(r, &mut files));
            let given = in_parts(&files, |f| Ok(self.keys.wanted(&fs::read_to_string(f).unwrap_or_default()))).unwrap_or_default();
            given.into_iter().flatten().flat_map(|n| ends_of(&n).filter(|e| self.keys.ends.contains_key(e)).map(|e| format!("…{e}")).chain([n.clone()]).collect::<Vec<_>>()).collect()
        })
    }
}

/// A file that a run changed, for `lost_but_there`.
pub struct Changed<'a> {
    pub module: &'a String,
    /// The untouched text without the deleted declarations and the sections that are hollow then, but with every word of its commands.
    pub left: String,
    pub new: String,
    /// Names that leave its commands on purpose.
    pub free: HashSet<&'a str>,
}

/// The check after the text is written: (module, line in `left`, name) for every name that a command lost though something it can mean
/// still stands, in this file or in one that it imports. `now`: the text of any module.
/// It knows nothing of the edits' own lists of words; names are read from the text alone.
pub fn lost_but_there(d: &Direct, imports: &Imports, changed: &[Changed], now: impl Fn(&str) -> Result<String, String> + Sync) -> Res<Vec<(String, usize, String)>> {
    let count = |names: &mut dyn Iterator<Item = String>| names.fold(HashMap::<String, usize>::new(), |mut all, n| { *all.entry(n).or_default() += 1; all });
    // names that the commands have less often than before
    let less = in_parts(changed, |c| {
        // the namespace of a `p2m_export` goes with its last word
        let names = |text: &str| {
            let words: HashSet<usize> = commands(text, &blank(text)).iter().filter(|x| x.word == "p2m_export").map(|x| x.at.start).collect();
            // `open X (a b)` and `open X renaming a → c` open a and b alone: the line goes with its last word though X still stands; a and b have a
            // row of their own
            let picks: HashSet<usize> = commands(text, &blank(text)).iter().filter(|x| !x.quoted && x.parts.iter().any(|p| matches!(p.1, "(" | "renaming"))).map(|x| x.at.start).collect();
            all_asked(text).into_iter().filter(|x| x.1.starts_with(':') || !words.contains(&x.0) && (x.1.starts_with('=') || !picks.contains(&x.0))).collect::<Vec<_>>()
        };
        let new = count(&mut names(&c.new).into_iter().map(|x| x.1));
        let old: Vec<(usize, String)> = names(&c.left).into_iter().filter(|x| !c.free.contains(x.1.trim_start_matches(['=', ':']))).collect();
        let had = count(&mut old.iter().map(|x| x.1.clone()));
        Ok(old.into_iter().filter(|x| had[&x.1] > new.get(&x.1).copied().unwrap_or(0)).collect::<Vec<_>>())
    })?;
    let some: Vec<(&Changed, &Vec<(usize, String)>)> = changed.iter().zip(&less).filter(|x| !x.1.is_empty()).collect();
    if some.is_empty() {
        return Ok(vec![]);
    }
    let (mut near, mut todo) = (BTreeSet::<&String>::new(), some.iter().map(|x| x.0.module).collect::<Vec<_>>());
    while let Some(m) = todo.pop() {
        if let Some((m, i)) = imports.get_key_value(m) && near.insert(m) { todo.extend(i) }
    }
    // all that these files ask for: a name in brackets is looked for in the namespace before it
    let asked: Vec<String> = some.iter().flat_map(|x| all_asked(&x.0.left)).map(|x| x.1).collect();
    let mut keys = Keys::new(asked.iter());
    let near: Vec<&String> = near.into_iter().collect();
    let given = in_parts(&near, |m| Ok(keys.wanted(&now(m)?)))?;
    let own = near.iter().zip(given).map(|(m, g)| (m.to_string(), g.into_iter().map(|n| keys.number(n)).collect())).collect();
    let s = Spaces { keys, wants: BTreeMap::new(), own, beyond: HashMap::new(), others: OnceLock::new(), roots: Spaces::roots(d) };
    let has = s.totals(imports, &some.iter().map(|x| x.0.module).collect::<Vec<_>>(), |m| &s.own[m]);
    Ok(in_parts(&some, |(c, old)| {
        let mut far = Bits::default();
        imports[c.module].iter().filter_map(|i| has.get(i)).for_each(|b| far.join(b));
        let seen = |n: &str| s.keys.has(&far, n) || s.others().contains(n);
        let any = |n: &str| s.keys.some(&has[c.module], n) || s.others().contains(&format!("…{n}"));
        // each word at its place, before and after: one that means nothing where it stands is no word that is lost, and none that stays
        let new = count(&mut found(&c.new, &seen, &any).into_iter().map(|x| x.1));
        let places: HashSet<(usize, String)> = found(&c.left, &seen, &any).into_iter().collect();
        let there: Vec<&(usize, String)> = old.iter().filter(|x| places.contains(x)).collect();
        let more = |n: &String| there.iter().filter(|x| x.1 == *n).count() > new.get(n).copied().unwrap_or(0);
        let mut told = HashSet::new();
        Ok(there.iter().filter(|x| more(&x.1) && told.insert(&x.1)).map(|x| (c.module.clone(), c.left[..x.0].matches('\n').count() + 1, x.1.trim_start_matches(['=', ':']).to_string())).collect::<Vec<_>>())
    })?.into_iter().flatten().collect())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn cut(text: &str) -> String {
        without(text, |_, n| ["X", "Y.Z", "=A.a", "A.X"].contains(&n)).unwrap_or("same".into())
    }

    #[test]
    fn every_form() {
        for (from, to) in [
            ("a\n\nopen X\n\nb\n", "a\n\nb\n"),
            ("open X\n", ""),
            ("open A X B\n", "open A B\n"),
            ("open scoped X\nb\n", "b\n"),
            ("open scoped A X\n", "open scoped A\n"),
            ("open A\n  X\n  B Y.Z\nb", "open A\n  B\nb"),
            ("open X\n  A\nX\n", "open A\nX\n"),
            ("open X in\ntheorem t : a\n", "theorem t : a\n"),
            ("open A X in\ntheorem X\n", "open A in\ntheorem X\n"),
            ("  open scoped X in exact X\n", "  exact X\n"),
            ("set_option a true in open X in\nb\n", "set_option a true in\nb\n"),
            ("open X (a b)\nb\n", "b\n"),
            ("open A (a b) in\n", "open A (b) in\n"),
            ("open A (a)\nb\n", "b\n"),
            ("open A hiding a\n", "open A\n"),
            ("open A hiding b a\n", "open A hiding b\n"),
            ("open X hiding a\n", ""),
            ("open A renaming a → c, b → d\n", "open A renaming b → d\n"),
            ("open A renaming b → c, a → d\n", "open A renaming b → c\n"),
            ("open A renaming a → c\nb\n", "b\n"),
            ("export X (a)\nb\n", "b\n"),
            ("p2m_open \"A X~h B\"\n", "p2m_open \"A B\"\n"),
            ("p2m_open \"X\" in\nb\n", "b\n"),
            ("p2m_open_scoped \"X\"\nb\n", "b\n"),
            ("p2m_reactivate \"X\"\nb\n", "b\n"),
            ("p2m_export \"X\" \"q\"\nb\n", "b\n"),
            ("p2m_export_all \"A\" \"X\"\nb\n", "b\n"),
            ("p2m_export_all \"X\" \"A\"\nb\n", "same"),
            ("-- open X\n/- open X -/\nopen A -- X\n  b", "same"),
            ("open_X X\nopen A\nX\n", "same"),
            ("open _root_.X\n", ""),
        ] {
            assert_eq!(cut(from), to, "{from}");
        }
    }

    #[test]
    fn names_of_a_text() {
        let text = "namespace A.B\n@[simp] private theorem C.d : x := y\nend B\nsection S\nstructure E where\nend S\nmutual\ndef f := 1\nend\ninstance : Q.R := 1\nend A\nclass inductive _root_.G.H\np2m_ns \"P.Q\"\n@[a,\n  b] theorem k : z\n";
        let mut n: Vec<String> = names(text).into_iter().collect();
        n.sort();
        assert_eq!(n, ["A", "A.B", "A.B.C", "A.B.C.d", "A.E", "A.f", "G", "G.H", "P", "P.Q", "k"]);
    }

    #[test]
    fn a_declaration_is_no_namespace() {
        let g = given("namespace A\ndef J : T := x\ntheorem K.k : T := x\nstructure S where\nend A\nscoped[P] notation x => y\nclass inductive C\n");
        let of = |n: &str| (g.contains(n), g.contains(&format!("={n}")));
        assert_eq!(["A.J", "A.K", "A.K.k", "A.S", "P", "C"].map(of), [(false, true), (true, true), (false, true), (true, true), (true, true), (true, true)]);
    }
}
