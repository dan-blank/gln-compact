//! `assume`: takes arguments that nobody reads out of the statements of theorems, with what every caller hands over for them.
//! `Unread.lean` says who reads what in the compiled proofs; the places are found in the text; what cannot be found for sure is held.
//! Definitions, structures and instances keep theirs: an unread argument there can still tell two types apart or steer inference.
use crate::{
    blocks::{Block, Blocks, Keep},
    direct::Held,
    text::*,
    tree::{Direct, Tree, tail},
    variables::*,
};
use auto_general::{
    Res,
    edit::{Edit, Place, Places},
    rounds::Message,
};
use serde::Deserialize;
use std::{
    collections::{BTreeMap, BTreeSet, HashMap, HashSet},
    fs,
    ops::Range,
};

const UNREAD: &str = include_str!("../../Unread.lean");
const FUNCTION: &str = "the theorem is passed as a function";

/// A row of `Unread.lean`, which says what the letters mean.
#[derive(Deserialize)]
pub struct Row {
    pub n: String,
    pub a: Vec<Arg>,
    #[serde(default)]
    p: Vec<(String, usize)>,
}

#[derive(Deserialize)]
pub struct Arg {
    pub n: String,
    pub b: String,
    pub t: String,
    #[serde(default)]
    pub h: String,
    #[serde(default)]
    r: bool,
    #[serde(default)]
    pub i: Vec<usize>,
    #[serde(default)]
    d: Vec<(String, usize)>,
}

pub fn rows(tree: &Tree, d: &Direct) -> Res<Vec<Row>> {
    let at = |f: &str| format!("{}/{f}", tree.state);
    let modules = tree.modules();
    auto_general::store::rough(at("Unread.lean"), "import Lean\n".to_string() + &modules.keys().map(|m| format!("import {m}\n")).collect::<String>() + UNREAD)?;
    auto_general::store::rough(at("facts.in"), modules.keys().cloned().collect::<Vec<_>>().join("\n"))?;
    let (ok, text) = tree.sandboxed(d, &at("Unread.lean"), &[("FACTS_IN", at("facts.in")), ("UNREAD_OUT", at("unread.out"))])?;
    if !ok {
        return Err(format!("reading the compiled proofs failed: {}", tail(&text)).into());
    }
    fs::read_to_string(at("unread.out"))?.lines().map(|l| Ok(serde_json::from_str(l)?)).collect()
}

fn is_name(c: char) -> bool {
    is_word(c) || "'!?«»".contains(c)
}

/// The end of a name with dots that starts at `i`.
pub fn name_end(code: &str, i: usize) -> usize {
    let end = code[i..].find(|c| !is_name(c) && c != '.').map_or(code.len(), |e| i + e);
    i + code[i..end].trim_end_matches('.').len()
}

/// Behind the bracket that closes the one at `i`.
pub fn closed(code: &str, i: usize) -> Option<usize> {
    let mut depth = 0;
    for (k, c) in code[i..].char_indices() {
        depth += "([{⟨⦃‹".contains(c) as i32 - ")]}⟩⦄›".contains(c) as i32;
        if depth == 0 {
            return Some(i + k + c.len_utf8());
        }
    }
    None
}

/// A place with the space before it.
pub fn with_space(code: &str, r: &Range<usize>) -> Range<usize> {
    code[..r.start].trim_end().len()..r.end
}

pub fn squeeze(text: &str) -> String {
    text.chars().filter(|c| !c.is_whitespace()).collect()
}

/// `(a b : T)`: its place, the places of the names (none for `[T]`) and the type.
pub struct Binder {
    pub place: Range<usize>,
    pub names: Vec<Range<usize>>,
    pub of: Range<usize>,
}

pub fn binder(code: &str, i: usize) -> Option<Binder> {
    let end = closed(code, i)?;
    let open = code[i..].chars().next()?.len_utf8();
    let inside = i + open..end - code[..end].chars().next_back()?.len_utf8();
    let (mut depth, mut colon) = (0, None);
    for (k, c) in code[inside.clone()].char_indices() {
        depth += "([{⟨⦃".contains(c) as i32 - ")]}⟩⦄".contains(c) as i32;
        if c == ':' && depth == 0 {
            colon = Some(inside.start + k);
            break;
        }
    }
    let names = colon.map_or(vec![], |c| code[inside.start..c].split_whitespace().map(|w| w.as_ptr() as usize - code.as_ptr() as usize).map(|s| s..name_end(code, s)).collect());
    Some(Binder { place: i..end, names, of: colon.map_or(inside.start, |c| c + 1)..inside.end })
}

/// The arguments written before the colon of the theorem in this piece.
pub fn signature(code: &str, own: Range<usize>) -> Option<Vec<Binder>> {
    let key = words(&code[own.clone()]).find(|w| matches!(w.1, "theorem" | "lemma" | "def" | "abbrev" | "instance"))?;
    let mut i = own.start + key.0 + key.1.len();
    i += code[i..].len() - code[i..].trim_start().len();
    i = name_end(code, i);
    if code[i..].starts_with(".{") {
        i = closed(code, i + 1)?;
    }
    let mut out = vec![];
    loop {
        i += code[i..].len() - code[i..].trim_start().len();
        if !code[i..own.end].starts_with(['(', '{', '[', '⦃']) {
            return code[i..].starts_with(':').then_some(out);
        }
        let b = binder(code, i)?;
        i = b.place.end;
        out.push(b);
    }
}

/// (binder, name in it) of each argument written here, and how many come from `variable`, before them.
pub fn align(text: &str, binders: &[Binder], r: &Row) -> Option<(Vec<(usize, Option<usize>)>, usize)> {
    let written: Vec<(usize, Option<usize>)> = binders.iter().enumerate().flat_map(|(i, b)| if b.names.is_empty() { vec![(i, None)] } else { (0..b.names.len()).map(|k| (i, Some(k))).collect() }).collect();
    let fits = |v: usize| -> Option<usize> {
        let mut same = 0;
        for ((i, k), a) in written.iter().zip(&r.a[v..]) {
            let name = k.map_or("_", |k| &text[binders[*i].names[k].clone()]);
            if !text[binders[*i].place.clone()].starts_with(&a.b) || name != "_" && name != a.n {
                return None;
            }
            same += (a.b == "[" && squeeze(&text[binders[*i].of.clone()]) == squeeze(&a.t)) as usize;
        }
        Some(same)
    };
    if written.is_empty() {
        return Some((written, r.a.len()));
    }
    let most = r.a.len().checked_sub(written.len())?;
    let (_, std::cmp::Reverse(first)) = (0..=most).filter_map(|v| Some((fits(v)?, std::cmp::Reverse(v)))).max()?;
    Some((written, first))
}

/// One thing handed over at a call.
struct Given {
    place: Range<usize>,
    /// `(h := x)`: h.
    name: Option<String>,
    /// Goes on to the end of the term: `fun`, `by`, `<|`.
    open: bool,
}

fn given(code: &str, line_column: usize, mut i: usize) -> Vec<Given> {
    const OPEN: [&str; 9] = ["fun", "λ", "by", "do", "if", "let", "have", "show", "match"];
    const STOP: [&str; 14] = ["at", "with", "using", "in", "then", "else", "from", "generalizing", "where", "termination_by", "decreasing_by", "theorem", "end", "calc"];
    let mut out = vec![];
    loop {
        let from = i;
        i += code[i..].len() - code[i..].trim_start().len();
        let rest = &code[i..];
        let Some(c) = rest.chars().next() else { return out };
        if i == from && !out.is_empty() {
            return out;
        }
        if let Some(n) = code[from..i].rfind('\n').map(|n| from + n + 1)
            && code[n..i].chars().count() <= line_column
        {
            return out; // the next tactic or command
        }
        if rest.starts_with("<|") || starts_with_word(rest, &OPEN) {
            out.push(Given { place: i..i, name: None, open: true });
            return out;
        }
        if starts_with_word(rest, &STOP) || !(is_name(c) || "([{⟨‹@↑⇑↥.∅⊤⊥".contains(c)) || rest.starts_with("..") {
            return out;
        }
        let start = i;
        let mut name = None;
        if c == '(' {
            let inside = rest[1..].trim_start();
            let n = &inside[..name_end(inside, 0)];
            name = Some(n.to_string()).filter(|_| !n.is_empty() && inside[n.len()..].trim_start().starts_with(":="));
        }
        while let Some(c) = code[i..].chars().next() {
            if "([{⟨‹".contains(c) {
                let Some(end) = closed(code, i) else { return out };
                i = end;
            } else if c.is_whitespace() || ")]}⟩›,;:|=<>+*/∣^-".contains(c) {
                break;
            } else {
                i += c.len_utf8();
            }
        }
        out.push(Given { place: start..i, name, open: false });
    }
}

/// Does the place stand in a list for `simp` and the like? There a theorem with fewer assumptions is as good.
fn in_list(code: &str, i: usize) -> Option<Range<usize>> {
    let (start, end) = crate::simp::find_simp_call(code, i)?;
    let word = code[..start].trim_end().rsplit(|c| !is_word(c)).next()?;
    matches!(word, "simp" | "simpa" | "only" | "simp_all" | "simp_arith" | "field_simp" | "linarith" | "nlinarith" | "grind").then_some(start..end)
}

/// What changes at a call when the arguments `goes` of `row` go. `at`: where Lean says the name is used.
fn call(code: &str, at: usize, row: &Row, goes: &BTreeSet<usize>) -> Result<Vec<Range<(usize, String)>>, &'static str> {
    let name = public(&row.n);
    let (space, last) = name.rsplit_once('.').unwrap_or(("", name));
    let all = code[at..].starts_with('@') || code[..at].ends_with('@');
    let mut start = at + code[at..].starts_with('@') as usize;
    let mut end = name_end(code, start);
    // `h.foo`: Lean names only `foo`
    if code[..start].ends_with('.') {
        let left = code[..start - 1].trim_end_matches(|c| is_name(c) || c == '.').len();
        if left == start - 1 && code[..left].ends_with([')', ']', '⟩']) {
            return Err("dot notation on a longer term");
        }
        start = if left == start - 1 { start } else { left };
    }
    let token = &code[start..end];
    let token = token.strip_prefix("_root_.").unwrap_or(token);
    let mut filled = None;
    let mut goes_on = false;
    if !ends(name, token) {
        if let Some(p) = prefixes(token).find(|p| ends(name, p)) {
            goes_on = p.len() < token.len(); // `foo.trans`
        } else if token.ends_with(&format!(".{last}")) {
            filled = Some(row.a.iter().position(|a| a.b == "(" && a.h == space).ok_or("dot notation that is not understood")?);
        } else if token.contains(&format!(".{last}.")) {
            return Err("dot notation that is not understood");
        } else {
            return Ok(vec![]); // another name for it, or a command that names it
        }
    }
    let piece = |r: Range<usize>, put: &str| (r.start, String::new())..(r.end, put.to_string());
    let mut out = vec![];
    if filled.is_some_and(|f| goes.contains(&f)) {
        if code[start..end].matches('.').count() != 1 {
            return Err("dot notation on a longer term");
        }
        if name.len() > end - start {
            return Err("`h.foo` would become the long name of the theorem");
        }
        out.push(piece(start..end, name));
    }
    if code[end..].starts_with(".{") {
        end = closed(code, end + 1).ok_or("brackets")?;
    }
    let line = code[..start].rfind('\n').map_or(0, |n| n + 1);
    let column = code[line..start].chars().take_while(|c| c.is_whitespace() || *c == '·').count();
    let handed = if goes_on { vec![] } else { given(code, column, end) };
    let named: HashSet<&str> = handed.iter().filter_map(|g| g.name.as_deref()).collect();
    let free = (0..row.a.len()).filter(|&j| (all || row.a[j].b == "(") && Some(j) != filled && !named.contains(row.a[j].n.as_str()));
    let place: HashMap<usize, &Given> = free.zip(handed.iter().filter(|g| g.name.is_none())).collect();
    let mut gone = 0;
    for &j in goes.iter().filter(|j| Some(**j) != filled) {
        let a = &row.a[j];
        let g = place.get(&j).copied().or_else(|| handed.iter().find(|g| g.name.as_deref() == Some(a.n.as_str())));
        match g {
            Some(g) if g.open => return Err("handed over by `fun`, `by` or `<|` without brackets"),
            Some(g) if code[g.place.clone()].contains("?") => return Err("a caller proves it as a goal of its own"),
            Some(g) => {
                out.push(piece(with_space(code, &g.place), ""));
                gone += 1;
            }
            None if a.b != "(" && !all || in_list(code, start).is_some() => {}
            None => return Err("a caller names the theorem without it"),
        }
    }
    let last = handed.last().map_or(end, |g| g.place.end);
    let (before, after) = (&code[..start], &code[last..]);
    let alone = |c: Option<char>| c.is_none_or(|c| c.is_whitespace() || "()[]{}⟨⟩,".contains(c));
    if gone > 0 && gone == handed.len() && !all && before.ends_with('(') && after.starts_with(')') && alone(before[..before.len() - 1].chars().next_back()) && alone(after[1..].chars().next()) {
        out.extend([piece(start - 1..start, ""), piece(last..last + 1, "")]);
    }
    Ok(out)
}

/// Where the text names `h`, without what is behind a dot.
fn mentions<'a>(code: &'a str, own: &Range<usize>, h: &'a str) -> impl Iterator<Item = Range<usize>> + 'a {
    let from = own.start;
    let piece = &code[own.clone()];
    piece.match_indices(h).map(move |(i, _)| from + i..from + i + h.len()).filter(move |r| !code[..r.start].ends_with(|c| is_name(c) || c == '.') && !code[r.end..].starts_with(is_name))
}

/// The word `h` as one item of a list for `simp`, with a comma; None: it stands elsewhere.
fn item(code: &str, r: &Range<usize>) -> Option<Range<usize>> {
    let list = in_list(code, r.start)?;
    let (before, after) = (code[..r.start].trim_end(), code[r.end..].trim_start());
    let to = code.len() - after.len();
    match (before.ends_with('['), before.ends_with(','), after.starts_with(','), after.starts_with(']')) {
        (true, _, _, true) => Some(with_space(code, &list)),
        (true, _, true, _) => Some(r.start..code.len() - after[1..].trim_start().len()),
        (_, true, true, _) | (_, true, _, true) => Some(before.len() - 1..to),
        _ => None,
    }
}

/// Why the statement of `b` must not change. Not a reason here: that it holds by definition (with fewer assumptions it still does), or that
/// a file outside has only the last part of its name.
pub fn stays(b: &Block, d: &Direct, inside: &BTreeSet<String>) -> Option<String> {
    match &b.keep {
        _ if !matches!(b.kind.as_str(), "theorem" | "lemma") || !d.here(&b.file) || !inside.is_empty() && !inside.contains(&b.file) => Some(String::new()),
        _ if b.meant_outside() => Some(Keep::Outside.to_string()),
        Some(k @ (Keep::Frozen | Keep::Named | Keep::Protected | Keep::Instance)) => Some(k.to_string()),
        Some(Keep::Attribute) if !b.simp => Some(Keep::Attribute.to_string()),
        _ => None,
    }
}

/// What goes together: a theorem's own arguments, or one `variable` (file, number) for all who take it.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Unit<'a> {
    Theorem(&'a str),
    Variable(&'a str, usize),
}

pub fn assume(tree: &Tree, blocks: &Blocks, d: &Direct, inside: &BTreeSet<String>) -> Res<(Vec<Edit>, Vec<Held>)> {
    let rows = rows(tree, d)?;
    let row: HashMap<&str, &Row> = rows.iter().map(|r| (r.n.as_str(), r)).collect();
    let owner: HashMap<&str, usize> = blocks.all.iter().enumerate().flat_map(|(i, b)| b.names.iter().map(move |n| (n.as_str(), i))).collect();
    let mut code = BTreeMap::<String, String>::new();
    for path in tree.modules().values() {
        code.insert(path.clone(), blank(&tree.read(path)?));
    }
    let shared = Shared::read(&rows, blocks, &owner, &code);
    let from = |n: &'_ str, j: usize| match shared.origin.get(&(n, j)) {
        Some(Origin::Variable(k)) => Some(*k),
        _ => None,
    };
    // where each theorem is named: file, byte, the declaration around it
    let mut named = HashMap::<&str, Vec<(&str, usize, Option<usize>)>>::new();
    for (m, path) in tree.modules() {
        let (path, text) = code.get_key_value(&path).ok_or("a file came up")?;
        let raw = tree.read(path)?;
        let places = Places::new(&raw);
        let mut mine: Vec<usize> = (0..blocks.all.len()).filter(|&i| blocks.all[i].file == *path).collect();
        mine.sort_by_key(|&i| blocks.all[i].start);
        for r in tree.references(&m)? {
            let Some((n, _)) = row.get_key_value(r.name.as_str()) else { continue };
            for u in &r.usages {
                let at = places.utf16(u[0], u[1]);
                let k = mine.partition_point(|&i| blocks.all[i].start <= at);
                let around = k.checked_sub(1).map(|k| mine[k]).filter(|&i| at < blocks.all[i].end);
                named.entry(n).or_default().push((path, at, around));
            }
        }
        let _ = text;
    }
    // the arguments that must stay, and why
    let mut stay = BTreeMap::<(&str, usize), String>::new();
    for r in &rows {
        for (n, k) in &r.p {
            if let Some((n, t)) = row.get_key_value(n.as_str()) {
                (*k..t.a.len()).for_each(|j| _ = stay.entry((n, j)).or_insert_with(|| FUNCTION.into()));
            }
        }
        let b = owner.get(r.n.as_str()).map(|&i| &blocks.all[i]);
        let Some(b) = b else { continue }; // made by Lean, and made again
        let why = stays(b, d, inside);
        if let Some(why) = why {
            (0..r.a.len()).for_each(|j| _ = stay.insert((&r.n, j), why.clone()));
        }
    }
    let direct: BTreeSet<(&str, usize)> = rows.iter().flat_map(|r| r.a.iter().enumerate().filter(|a| a.1.r).map(|a| (r.n.as_str(), a.0))).collect();
    loop {
        // read in the end: by itself, by a type that stays, or by what it is handed to
        let mut read: BTreeSet<(&str, usize)> = direct.iter().chain(stay.keys()).copied().collect();
        loop {
            let more: Vec<_> = rows.iter().flat_map(|r| r.a.iter().enumerate().map(move |(j, a)| (r, j, a)))
                .filter(|(r, j, a)| !read.contains(&(r.n.as_str(), *j)) && (a.i.iter().any(|i| read.contains(&(r.n.as_str(), *i))) || a.d.iter().any(|(n, k)| !row.contains_key(n.as_str()) || read.contains(&(n.as_str(), *k)))))
                .map(|(r, j, _)| (r.n.as_str(), j)).collect();
            if more.is_empty() {
                break;
            }
            read.extend(more);
        }
        let goes: BTreeMap<&str, BTreeSet<usize>> = rows.iter().filter(|r| owner.contains_key(r.n.as_str()))
            .map(|r| (r.n.as_str(), (0..r.a.len()).filter(|&j| !read.contains(&(r.n.as_str(), j))).collect::<BTreeSet<_>>())).filter(|x| !x.1.is_empty()).collect();
        // a `variable` that a theorem no longer names is gone from it by itself; for a class, or one that `include` adds, its line changes
        let mut units = BTreeMap::<Unit, BTreeMap<&str, BTreeSet<usize>>>::new();
        for (n, args) in &goes {
            let (r, b) = (row[n], &blocks.all[owner[n]]);
            let (file, text) = code.get_key_value(&b.file).ok_or("a file came up")?;
            let lines = &shared.lines[file.as_str()];
            let forced = |j: usize| from(n, j).is_some_and(|k| included(text, &lines[k].0, b.start));
            let plain = |j: usize| r.a[j].b != "[" && from(n, j).is_some() && !forced(j);
            let changes = |j: usize| from(n, j).filter(|_| if r.a[j].b == "[" { !args.iter().any(|&i| plain(i) && r.a[i].i.contains(&j)) } else { forced(j) });
            for &j in args {
                let k = changes(j).or_else(|| from(n, j).and_then(|_| r.a[j].i.iter().filter(|i| args.contains(i)).find_map(|&i| changes(i))));
                units.entry(k.map_or(Unit::Theorem(n), |k| Unit::Variable(file, k))).or_default().entry(n).or_default().insert(j);
            }
        }
        let (mut pieces, mut trouble) = (BTreeMap::<Unit, Vec<Place>>::new(), vec![]);
        let place = |file: &str, r: Range<usize>, put: String| Place { file: file.into(), start: r.start, end: r.end, put };
        for (u, some) in &units {
            for (n, args) in some {
                for (file, at, _) in named.get(n).into_iter().flatten() {
                    match call(&code[*file], *at, row[n], args) {
                        Ok(more) => pieces.entry(*u).or_default().extend(more.into_iter().map(|r| place(file, r.start.0..r.end.0, r.end.1))),
                        Err(why) => args.iter().for_each(|&j| trouble.push((*n, j, why.to_string()))),
                    }
                }
            }
        }
        let mut cut = BTreeMap::<&str, Vec<Range<usize>>>::new();
        pieces.values().flatten().for_each(|p| cut.entry(code.get_key_value(&p.file).map_or("", |x| x.0)).or_default().push(p.start..p.end));
        // a name from a `variable` line that goes must not stand in the text of the proof
        for (n, args) in &goes {
            let b = &blocks.all[owner[n]];
            let (text, own) = (&code[&b.file], b.start..b.end);
            let binders = signature(text, own.clone()).unwrap_or_default();
            let going = |x: &Binder| args.iter().any(|&o| matches!(shared.origin.get(&(*n, o)), Some(Origin::Own(t)) if *t == x.of));
            let gone = |m: &Range<usize>| binders.iter().any(|x| x.place.contains(&m.start) && going(x)) || cut.get(b.file.as_str()).is_some_and(|c| c.iter().any(|c| c.start <= m.start && m.end <= c.end));
            for &j in args.iter().filter(|&&j| from(n, j).is_some() && row[n].a[j].b != "[") {
                if mentions(text, &own, &row[n].a[j].n).any(|m| !gone(&m)) {
                    trouble.push((*n, j, "the text of the proof names it".into()));
                }
            }
        }
        // put back, it is handed over again, or named by a type again: so what a caller no longer has must come back too
        let needs = |u: &Unit| -> Vec<Unit> {
            let mine = |n: &str, j: usize| units[u].get(n).is_some_and(|args| args.contains(&j));
            let back = |n: &str, j: usize| row[n].a[j].d.iter().any(|(t, k)| mine(t, *k)) || row[n].a[j].i.iter().any(|&i| mine(n, i));
            units.iter().filter(|(o, some)| *o != u && some.iter().any(|(n, args)| args.iter().any(|&j| back(n, j)))).map(|x| *x.0).collect()
        };
        let id = |u: &Unit| match u {
            Unit::Theorem(n) => public(n).to_string(),
            Unit::Variable(file, k) => format!("variable {} of {}", code[*file][shared.lines[file][*k].0.binder.place.clone()].split_whitespace().collect::<Vec<_>>().join(" "), public(shared.takers[&(*file, *k)][0].0)),
        };
        let mut edits = vec![];
        for (u, some) in &units {
            let Unit::Variable(file, k) = *u else { continue };
            let (text, lines) = (&code[file], &shared.lines[file]);
            // who takes it, one row per declaration that keeps it
            let mut takers = BTreeMap::<usize, Vec<(&str, usize)>>::new();
            shared.takers[&(file, k)].iter().for_each(|w| takers.entry(owner[w.0]).or_default().push(*w));
            let gone = |w: &(&str, usize)| some.get(w.0).is_some_and(|a| a.contains(&w.1));
            let keep: Vec<(&usize, &Vec<(&str, usize)>)> = takers.iter().filter(|t| !t.1.iter().all(gone)).collect();
            let (mut why, mut names) = (None, BTreeSet::<String>::new());
            for (b, who) in &keep {
                for (n, j) in *who {
                    let behind: Vec<usize> = (j + 1..row[n].a.len()).filter(|&i| from(n, i).is_some() && !goes.get(n).is_some_and(|g| g.contains(&i))).collect();
                    if behind.is_empty() {
                        continue; // written behind the name it is where it was
                    }
                    names.insert(public(n).into());
                    let all = |x: &(&str, usize, _)| code[x.0][x.1..].starts_with('@') || code[x.0][..x.1].ends_with('@');
                    if behind.iter().any(|i| row[n].a[*j].i.contains(i)) {
                        why = Some("a `variable` behind it needs it");
                    } else if row[n].a[*j].b == "(" || named.get(n).is_some_and(|x| x.iter().any(all)) {
                        why = Some("callers would have to change the order of what they hand over");
                    } else if blocks.all[**b].keep == Some(Keep::Frozen) || blocks.all[**b].meant_outside() {
                        why = Some("files outside name a theorem that shares its `variable` line");
                    }
                }
            }
            let write: Vec<Range<usize>> = keep.iter().map(|(b, _)| blocks.all[**b].start..blocks.all[**b].end).collect();
            let found = why.map_or_else(|| take_off(text, lines, k, takers.len(), &write, &|o| units.contains_key(&Unit::Variable(file, o))), Err);
            let (mine, together) = match found {
                Ok(x) => x,
                Err(why) => {
                    some.iter().for_each(|(n, args)| args.iter().for_each(|&j| trouble.push((*n, j, why.to_string()))));
                    continue;
                }
            };
            let mut also: Vec<Place> = mine.into_iter().map(|(r, put)| place(file, r, put)).collect();
            let main = also.remove(0);
            for n in some.keys() {
                // nothing is written there, but an error there is the fault of this
                let b = &blocks.all[owner[n]];
                also.push(place(file, b.start..b.start, String::new()));
            }
            also.extend(pieces.remove(u).unwrap_or_default());
            names.extend(some.keys().map(|n| public(n).to_string()));
            let needs = needs(u).iter().map(&id).chain(together.iter().map(|&o| id(&Unit::Variable(file, o)))).collect();
            let mark = text[lines[k].0.binder.place.clone()].to_string();
            edits.push(Edit { file: main.file, start: main.start, end: main.end, put: main.put, also, names: names.into_iter().collect(), id: id(u), needs, mark, ..Default::default() });
        }
        for (u, some) in &units {
            let Unit::Theorem(n) = *u else { continue };
            let args = &some[n];
            let n = &n;
            let (r, b) = (row[n], &blocks.all[owner[n]]);
            let (text, own) = (&code[&b.file], b.start..b.end);
            let mut hold = |j: usize, why: &str| trouble.push((*n, j, why.to_string()));
            let Some(binders) = signature(text, own.clone()) else {
                args.iter().for_each(|&j| hold(j, "the beginning of the theorem was not understood"));
                continue;
            };
            let Some((written, first)) = align(text, &binders, r) else {
                args.iter().for_each(|&j| hold(j, "the arguments in the text do not match those of Lean"));
                continue;
            };
            let (mut mine, mut lost) = (vec![], vec![]);
            for &j in args {
                let a = &r.a[j];
                if j < first {
                    if from(n, j).is_none() {
                        hold(j, NOT_FOUND);
                    }
                    continue;
                }
                let Some(&(i, k)) = written.get(j - first) else {
                    hold(j, "it stands behind the colon");
                    continue;
                };
                let whole = &binders[i];
                let all = (0..whole.names.len()).all(|k| written.iter().position(|w| *w == (i, Some(k))).is_some_and(|p| args.contains(&(first + p))));
                mine.push(match k {
                    Some(0) if !all => whole.names[0].start..text.len() - text[whole.names[0].end..].trim_start().len(),
                    Some(k) if !all => with_space(text, &whole.names[k]),
                    _ => with_space(text, &whole.place),
                });
                lost.push(if a.b == "[" { format!("[{}]", a.t) } else { a.n.clone() });
                let Some(h) = k.map(|k| &text[whole.names[k].clone()]).filter(|h| *h != "_") else { continue };
                for m in mentions(text, &own, h) {
                    if whole.place.contains(&m.start) || cut.get(b.file.as_str()).is_some_and(|c| c.iter().any(|c| c.start <= m.start && m.end <= c.end)) {
                        continue;
                    }
                    let gone_with = args.iter().filter_map(|&o| written.get(o.checked_sub(first)?)).any(|w| binders[w.0].place.contains(&m.start));
                    match item(text, &m) {
                        _ if gone_with => {}
                        Some(r) => mine.push(r),
                        None => hold(j, "the text of the proof names it"),
                    }
                }
            }
            mine.sort_by_key(|r| (r.start, std::cmp::Reverse(r.end)));
            mine.dedup();
            let mut also: Vec<Place> = mine.into_iter().map(|r| place(&b.file, r, String::new())).collect();
            also.extend(pieces.remove(u).unwrap_or_default());
            if also.is_empty() {
                continue;
            }
            let main = also.remove(0);
            let needs = needs(u).iter().map(&id).collect();
            edits.push(Edit { file: main.file, start: main.start, end: main.end, put: main.put, also, names: vec![public(n).into()], id: public(n).into(), needs, mark: lost.join(" "), ..Default::default() });
        }
        if trouble.is_empty() {
            let mut held: Vec<Held> = vec![];
            for ((n, j), why) in stay.iter().filter(|x| !x.1.is_empty() && !direct.contains(x.0)) {
                let (Some(&b), a) = (owner.get(n), &row[n].a[*j]) else { continue };
                // named by a type that is read anyway: not worth a row
                if !a.i.iter().any(|i| direct.contains(&(*n, *i))) {
                    let b = &blocks.all[b];
                    held.push(Held { file: b.file.clone(), start: b.start, name: format!("{} {}", public(n), if a.b == "[" { format!("[{}]", a.t) } else { a.n.clone() }), why: why.clone() });
                }
            }
            // from what an edit is called to the key it has
            let mut labels = BTreeMap::<String, Vec<String>>::new();
            edits.iter().for_each(|e| labels.entry(e.id.clone()).or_default().push(e.label()));
            edits.iter_mut().for_each(|e| e.needs = e.needs.iter().filter_map(|n| labels.get(n)).flatten().cloned().collect());
            return Ok((edits, held));
        }
        for (n, j, why) in trouble {
            stay.entry((n, j)).or_insert(why);
        }
    }
}

/// The edits at fault: those named in the message, else those with a piece in the declaration where it stands. `old`: the untouched text.
pub fn blame(error: &Message, edits: &[&Edit], old: &str) -> Vec<usize> {
    let mut pieces: Vec<(usize, isize, usize)> = vec![];
    for (i, e) in edits.iter().enumerate() {
        let main = Place { file: e.file.clone(), start: e.start, end: e.end, put: e.put.clone() };
        for p in std::iter::once(&main).chain(&e.also).filter(|p| p.file == error.file) {
            pieces.push((p.start, p.put.matches('\n').count() as isize - old[p.start..p.end].matches('\n').count() as isize, i));
        }
    }
    pieces.sort();
    let line = |at: usize| old[..at].matches('\n').count() as isize + 1;
    let (mut moved, mut at) = (0, error.line as isize);
    for (start, delta, _) in &pieces {
        if line(*start) + moved < error.line as isize {
            moved += delta;
            at = error.line as isize - moved;
        }
    }
    let begins = |l: &str| l.starts_with(|c: char| c.is_alphabetic() || c == '@' || c == '/') && !l.starts_with("omit ");
    let lines: Vec<&str> = old.lines().collect();
    let here = (at.max(1) as usize - 1).min(lines.len().saturating_sub(1));
    let theorem = |l: &str| starts_with_word(l, &["theorem", "lemma", "private", "protected", "def", "instance", "noncomputable", "example"]) || l.starts_with('@');
    let from = (0..=here).rev().find(|&i| theorem(lines[i])).unwrap_or(0);
    let to = (here + 1..lines.len()).find(|&i| begins(lines[i])).unwrap_or(lines.len());
    // a docstring above belongs to it: `omit ... in` stands there
    let from = if from > 0 && lines[from - 1].trim_end().ends_with("-/") { (0..from).rev().find(|&i| lines[i].trim_start().starts_with("/-")).unwrap_or(from) } else { from };
    let near: BTreeSet<usize> = pieces.iter().filter(|p| (from as isize + 1..=to as isize).contains(&line(p.0))).map(|p| p.2).collect();
    let quoted: HashSet<&str> = tokens(&error.text).collect();
    let said: Vec<usize> = near.iter().copied().filter(|&i| edits[i].names.iter().any(|n| quoted.iter().any(|q| ends(n, q)))).collect();
    if said.is_empty() { near.into_iter().collect() } else { said }
}
