//! The `variable` lines: which arguments of a declaration come from there, who shares each of them, and how one is taken off the line.
//! One decision for everything that takes it: needed by nobody or by few, it leaves the line and is written on those few; needed by more,
//! it stays for all. No `omit ... in` is ever added; those that lose their object go. The code lines must not become more.
use crate::{
    assume::{Arg, Binder, Row, align, binder, closed, name_end, signature, squeeze, with_space},
    blocks::Blocks,
    text::*,
};
use std::{
    collections::{BTreeMap, HashMap},
    ops::Range,
};

pub const NOT_FOUND: &str = "it comes from a `variable` that was not found";
pub const MOST: &str = "too many others that share its `variable` line need it";
const GROW: &str = "text would grow";
const WIDTH: usize = 100;

/// One binder of a `variable` command, and that command up to its last binder.
pub struct Variable {
    pub binder: Binder,
    pub command: Range<usize>,
}

impl Variable {
    fn is_class(&self, code: &str) -> bool {
        code[self.binder.place.clone()].starts_with('[')
    }

    /// How `omit` and `include` name it.
    fn word<'a>(&self, code: &'a str) -> Option<&'a str> {
        match &self.binder.names[..] {
            _ if self.is_class(code) => Some(&code[self.binder.place.clone()]),
            [one] => Some(&code[one.clone()]),
            _ => None,
        }
    }
}

/// All of a file. Not those of `variable ... in`.
pub fn variables(code: &str) -> Vec<Variable> {
    let (mut out, mut at) = (vec![], 0);
    for line in code.split_inclusive('\n') {
        let start = at;
        at += line.len();
        if !starts_with_word(line, &["variable"]) {
            continue;
        }
        let (mut i, mut mine) = (start + "variable".len(), vec![]);
        loop {
            let next = i + code[i..].len() - code[i..].trim_start().len();
            if !code[next..].starts_with(['(', '[', '{', '⦃']) {
                break;
            }
            let Some(b) = binder(code, next) else { break };
            i = b.place.end;
            mine.push(b);
        }
        if !starts_with_word(code[i..].trim_start(), &["in"]) {
            out.extend(mine.into_iter().map(|binder| Variable { binder, command: start..i }));
        }
    }
    out
}

/// Where the section in which `from` stands is closed.
fn section_end(code: &str, from: usize) -> usize {
    let (mut depth, mut at) = (0, from);
    for line in code[from..].split_inclusive('\n') {
        // (the command `noncomputable section` as well)
        let l = line.trim_start_matches("@[expose] ").trim_start_matches("public ").trim_start_matches("noncomputable ");
        if at > from {
            depth += starts_with_word(l, &["section", "namespace"]) as i32 - starts_with_word(l, &["end"]) as i32;
        }
        if depth < 0 {
            return at;
        }
        at += line.len();
    }
    code.len()
}

/// Where an argument is written: in the `variable` with this number, or by the declaration itself (the place of its type).
pub enum Origin {
    Variable(usize),
    Own(Range<usize>),
}

pub struct Shared<'a> {
    /// Per file, with the end of the section each one stands in.
    pub lines: HashMap<&'a str, Vec<(Variable, usize)>>,
    /// Also for definitions and instances. Missing: not found.
    pub origin: HashMap<(&'a str, usize), Origin>,
    /// (file, number of the variable) -> who takes it from there.
    pub takers: BTreeMap<(&'a str, usize), Vec<(&'a str, usize)>>,
}

impl<'a> Shared<'a> {
    pub fn read(rows: &'a [Row], blocks: &'a Blocks, owner: &HashMap<&str, usize>, code: &'a BTreeMap<String, String>) -> Self {
        let mut s = Shared { lines: HashMap::new(), origin: HashMap::new(), takers: BTreeMap::new() };
        for (file, text) in code {
            s.lines.insert(file, variables(text).into_iter().map(|v| (section_end(text, v.command.start), v)).map(|(end, v)| (v, end)).collect());
        }
        for r in rows.iter().filter(|r| !public(&r.n).contains("._")) {
            let Some(b) = owner.get(r.n.as_str()).map(|&i| &blocks.all[i]) else { continue };
            let Some((file, text)) = code.get_key_value(&b.file) else { continue };
            let own = signature(text, b.start..b.end).and_then(|s| Some((align(text, &s, r)?, s)));
            for (j, a) in r.a.iter().enumerate() {
                let at = match &own {
                    Some(((written, first), binders)) if j >= *first => written.get(j - first).map(|w| Origin::Own(binders[w.0].of.clone())),
                    _ => source(text, &s.lines[file.as_str()], b.start, a).map(Origin::Variable),
                };
                if let Some(Origin::Variable(k)) = at {
                    s.takers.entry((file, k)).or_default().push((&r.n, j));
                }
                at.map(|at| s.origin.insert((&r.n, j), at));
            }
        }
        s
    }
}

/// The `variable` that `a` comes from, for a declaration at `at`.
fn source(code: &str, lines: &[(Variable, usize)], at: usize, a: &Arg) -> Option<usize> {
    let open = |k: &usize| lines[*k].0.command.end < at && at < lines[*k].1;
    let of = |k: usize| code[lines[k].0.binder.of.clone()].trim();
    let mut all = (0..lines.len()).rev().filter(|&k| lines[k].0.is_class(code) == (a.b == "["));
    if a.b != "[" {
        return all.find(|&k| lines[k].0.binder.names.iter().any(|n| code[n.clone()] == a.n) && open(&k));
    }
    let all: Vec<usize> = all.collect();
    if let Some(&k) = all.iter().find(|&&k| squeeze(of(k)) == squeeze(&a.t) && open(&k)) {
        return Some(k);
    }
    // Lean prints it differently: the only one of this class
    let class = a.h.rsplit('.').next().filter(|c| !c.is_empty())?;
    let mut same = all.into_iter().filter(|&k| of(k).split_whitespace().next().is_some_and(|w| w.rsplit('.').next() == Some(class)) && open(&k));
    same.next().filter(|_| same.next().is_none())
}

/// `omit a [B] in`, `include a`.
struct Command {
    omit: bool,
    /// For the next declaration only.
    one: bool,
    /// With its line, if nothing else stands there.
    place: Range<usize>,
    items: Vec<Range<usize>>,
}

fn commands(code: &str, part: Range<usize>) -> Vec<Command> {
    let (mut out, mut at) = (vec![], part.start);
    for line in code[part].split_inclusive('\n') {
        let start = at;
        at += line.len();
        let Some(word) = ["omit", "include"].into_iter().find(|w| starts_with_word(line, &[w])) else { continue };
        let (mut i, mut items) = (start + word.len(), vec![]);
        let one = loop {
            i += code[i..at].len() - code[i..at].trim_start().len();
            let end = if code[i..].starts_with('[') { closed(code, i).unwrap_or(i) } else { name_end(code, i) };
            if &code[i..end] == "in" {
                i = end + code[end..at].len() - code[end..at].trim_start().len();
                break true;
            }
            if end <= i || end > at {
                break false;
            }
            items.push(i..end);
            i = end;
        };
        out.push(Command { omit: word == "omit", one, place: start..i, items });
    }
    out
}

/// Is it added by `include` to the declaration at `at`, whether that names it or not?
pub fn included(code: &str, v: &Variable, at: usize) -> bool {
    let Some(name) = v.word(code) else { return false };
    let above = with_prefix(code, at);
    let head = at + words(&code[at..]).find(|w| matches!(w.1, "theorem" | "lemma" | "def" | "instance" | "abbrev")).map_or(0, |w| w.0);
    let mut on = false;
    for c in commands(code, v.command.end..head) {
        let here = if c.one { c.place.start >= above } else { section_end(code, c.place.start) > at };
        if here && c.items.iter().any(|i| code[i.clone()] == *name) {
            on = !c.omit;
        }
    }
    on
}

/// Behind the name of the declaration in this piece: an argument written here comes right after those of the `variable`s.
fn behind_name(code: &str, own: Range<usize>) -> Option<usize> {
    let key = words(&code[own.clone()]).find(|w| matches!(w.1, "theorem" | "lemma" | "def" | "abbrev" | "instance" | "structure" | "class" | "inductive"))?;
    let mut i = own.start + key.0 + key.1.len();
    let skip = |i: usize| i + code[i..].len() - code[i..].trim_start().len();
    if code[skip(i)..].starts_with("(priority") {
        i = closed(code, skip(i))?;
    }
    let end = name_end(code, skip(i));
    i = if end > skip(i) { end } else { i };
    if code[i..].starts_with(".{") { closed(code, i + 1) } else { Some(i) }
}

pub type Piece = (Range<usize>, String);

/// The pieces of text that take `lines[k]` off its line and write it on the declarations `write` (their places); the first one is on the line.
/// `all`: how many take it now. `goes`: is this one of the same file taken off as well? The numbers returned besides are those that share a
/// command with it of which nothing is left: they go together or not at all.
pub fn take_off(code: &str, lines: &[(Variable, usize)], k: usize, all: usize, write: &[Range<usize>], goes: &dyn Fn(usize) -> bool) -> Result<(Vec<Piece>, Vec<usize>), &'static str> {
    let (v, end) = &lines[k];
    v.word(code).ok_or("its `variable` has several names")?;
    let same = |k: usize, item: &str| lines[k].0.word(code).is_some_and(|w| squeeze(w) == squeeze(item));
    let mut together = vec![];
    // a binder or an item goes alone, or with the whole command if nothing is left of it
    let mut cut = |command: Range<usize>, own: &Range<usize>, others: Vec<Option<usize>>| -> Piece {
        let others: Option<Vec<usize>> = others.into_iter().map(|o| o.filter(|&o| goes(o))).collect();
        let Some(others) = others else { return (with_space(code, own), String::new()) };
        together.extend(others.into_iter().filter(|&o| o != k));
        (command, String::new())
    };
    let line_end = |i: usize| code[i..].find('\n').map_or(code.len(), |n| i + n + 1);
    let mut whole = v.command.start..line_end(v.command.end);
    if code[..whole.start].ends_with("\n\n") && code[whole.end..].starts_with('\n') {
        whole.end += 1; // not two blank lines
    }
    let on_line = (0..lines.len()).filter(|&o| lines[o].0.command == v.command).map(Some).collect();
    let mut pieces = vec![cut(whole, &v.binder.place, on_line)];
    let mut omitted = 0;
    for c in commands(code, v.command.end..*end) {
        for i in c.items.iter().filter(|i| same(k, &code[(*i).clone()])) {
            omitted += (c.omit && c.one) as usize;
            let visible = |item: &Range<usize>| (0..lines.len()).rev().find(|&o| lines[o].0.command.end <= item.start && item.start < lines[o].1 && same(o, &code[item.clone()]));
            pieces.push(cut(c.place.clone(), i, c.items.iter().map(visible).collect()));
        }
    }
    if write.len() > 1 && write.len() * 3 > all + omitted {
        return Err(MOST);
    }
    let text = code[v.binder.place.clone()].split_whitespace().collect::<Vec<_>>().join(" ");
    for own in write {
        let at = behind_name(code, own.clone()).ok_or("no place to write it on a declaration that needs it")?;
        let line = code[..at].rfind('\n').map_or(0, |n| n + 1)..line_end(at);
        let wide = code[line].trim_end().chars().count() + 1 + text.chars().count() > WIDTH;
        pieces.push((at..at, format!("{}{text}", if wide { "\n    " } else { " " })));
    }
    let lines_of = |t: &str| t.matches('\n').count();
    let less: usize = pieces.iter().map(|(r, _)| if code[..r.start].ends_with('\n') || r.start == 0 { code[r.clone()].lines().filter(|l| !l.trim().is_empty()).count() } else { lines_of(&code[r.clone()]) }).sum();
    if pieces.iter().map(|p| lines_of(&p.1)).sum::<usize>() > less {
        return Err(GROW);
    }
    Ok((pieces, together))
}
