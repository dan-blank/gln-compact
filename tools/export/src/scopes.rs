//! The scopes and options of a Lean file from its text: the commands as Lean reads them, and what holds before each of them.
//! Compared with Lean's own scopes on gln, from empty options: what the library sets comes from `lakefile.rs`.
use crate::{lakefile::{Opts, normal}, source::{self, Command}};

/// What a command does to the scopes. `Other(n)`: it may change what holds in the innermost n scopes; 0: nothing that ends with a scope.
#[derive(Clone, PartialEq, Debug)] pub enum Kind { Open { names: Vec<String>, space: bool, bare: bool }, End(Vec<String>), Set(String, String), Other(usize) }
/// `x in c` stands as Lean reads it: a nameless section, x, c, end; the four carry the number of the item.
#[derive(Debug)] pub struct Cmd { pub kind: Kind, pub start: usize, pub end: usize, pub hidden: bool }

fn parts(name: &str) -> Vec<String> {
    let (mut out, mut q) = (vec![String::new()], false);
    for c in name.chars() { match c { '«' => q = true, '»' => q = false, '.' if !q => out.push(String::new()), _ => out.last_mut().unwrap().push(c) } }
    out
}
fn words(code: &str) -> impl Iterator<Item = (usize, &str)> { code.split_whitespace().map(move |w| (w.as_ptr() as usize - code.as_ptr() as usize, w)) }
/// Continuations of a command that may stand in column 0.
const GOES_ON: [&str; 26] = ["structure", "class", "inductive", "coinductive", "instance", "abbrev", "alias", "opaque", "axiom", "irreducible_def", "example", "nonrec", "theorem", "lemma", "def", "where", "by", "termination_by", "termination_by?", "decreasing_by", "deriving", "private", "protected", "noncomputable", "public", "at"];
const SPECIAL: [&str; 32] = ["open", "export", "attribute", "set_option", "include", "omit", "seal", "unseal", "local", "scoped", "notation", "notation3", "infix", "infixl", "infixr", "prefix", "postfix", "macro", "macro_rules", "syntax", "elab", "elab_rules", "variable", "universe", "section", "namespace", "end", "mutual", "add_decl_doc", "suppress_compilation", "simproc", "unif_hint"];

/// Commands that the reader does not know by itself: they count as limiting their scope.
const OURS: [&str; 3] = ["grind_pattern", "if_missing", "later_mathlib"];

/// The value of an option: from the text, since strings are blank in the code. The place behind it.
fn value(text: &str, from: usize) -> Option<(String, usize)> {
    let at = from + text[from..].len() - text[from..].trim_start().len(); let r = &text[at..];
    if let Some(s) = r.strip_prefix('"') { let n = s.find('"')?; return (!s[..n].contains('\\')).then(|| (r[..n + 2].into(), at + n + 2)); }
    let n = r.find(|c: char| !(c.is_alphanumeric() || c == '_')).unwrap_or(r.len()); (n > 0).then(|| (normal(&r[..n]), at + n))
}

/// The commands, or why the text is not understood.
pub fn commands(f: &source::SourceFile) -> Result<Vec<Cmd>, String> {
    let (mut out, mut mutual) = (vec![], 0usize); let line = |at: usize| f.text[..at].matches('\n').count() + 1;
    let first = f.items.first().map_or(f.code.len(), |i| i.start);
    if let Some((at, w)) = words(&f.code[..first]).find(|w| !matches!(w.1, "module" | "import" | "public" | "meta" | "prelude" | "all") && !w.1.starts_with(|c: char| c.is_uppercase() || c == '«')) { return Err(format!("{} text before the first command: {w}", line(at))) }
    for i in &f.items {
        let (mut at, mut inside) = (i.start + f.code[i.start..i.end].len() - f.code[i.start..i.end].trim_start().len(), 0);
        // prefixes `x in`
        loop {
            let code = &f.code[at..i.end]; let Some((_, w)) = words(code).next() else { break };
            let end = match w {
                "set_option" => { let Some((n, name)) = words(code).nth(1) else { return Err(format!("{} set_option without name", line(at))) };
                    let Some((v, to)) = value(&f.text, at + n + name.len()) else { return Err(format!("{} set_option without value", line(at))) };
                    let kind = Kind::Set(name.into(), v); let after = words(&f.code[to..i.end]).next();
                    if after.is_none_or(|x| x.1 != "in") { if mutual == 0 { out.push(Cmd { kind, start: at, end: to, hidden: false }); } if let Some(x) = after { return Err(format!("{} behind set_option: {}", line(at), x.1)) } at = i.end; break }
                    let to = to + after.unwrap().0 + 2; if mutual == 0 { out.push(Cmd { kind: Kind::Open { names: vec![], space: false, bare: true }, start: at, end: at, hidden: true }); out.push(Cmd { kind, start: at, end: to, hidden: false }); } to }
                "open" | "omit" | "include" | "variable" | "universe" | "attribute" | "seal" | "unseal" | "p2m_open" | "p2m_open_scoped" => {
                    // the first ` in` before another command word
                    let Some((n, _)) = words(code).skip(1).take_while(|x| !SPECIAL.contains(&x.1) || matches!(x.1, "scoped" | "local")).find(|x| x.1 == "in") else { break };
                    if n + 2 >= code.trim_end().len() { break }
                    let to = at + n + 2; if mutual == 0 { out.push(Cmd { kind: Kind::Open { names: vec![], space: false, bare: true }, start: at, end: at, hidden: true }); out.push(Cmd { kind: Kind::Other(1), start: at, end: to, hidden: false }); } to }
                _ => break,
            };
            inside += (mutual == 0) as usize; at = end + f.code[end..i.end].len() - f.code[end..i.end].trim_start().len();
        }
        if at < i.end {
            let code = &f.code[at..i.end]; let ws: Vec<&str> = code.split_whitespace().collect();
            let k = ws.iter().position(|w| !matches!(*w, "noncomputable" | "public" | "meta" | "@[expose]")).unwrap_or(0); let name = ws.get(k + 1).map_or(vec![], |n| parts(n));
            let kind = match ws[k] {
                "mutual" => { if mutual == 0 { out.push(Cmd { kind: Kind::Other(0), start: at, end: i.end, hidden: false }) } mutual += 1; None }
                "end" if mutual > 0 && name.is_empty() => { mutual -= 1; None }
                "section" | "namespace" | "end" if mutual > 0 => return Err(format!("{} {} in mutual", line(at), ws[k])),
                "section" | "namespace" | "end" if ws.len() > k + 2 => return Err(format!("{} behind {}: {}", line(at), ws[k], ws[k + 2])),
                "namespace" if name.is_empty() => return Err(format!("{} namespace without name", line(at))),
                "section" => Some(Kind::Open { names: name, space: false, bare: k == 0 }), "namespace" => Some(Kind::Open { names: name, space: true, bare: false }), "end" => Some(Kind::End(name)),
                _ => {
                    let own = matches!(i.command, Command::Context | Command::Meta) && !matches!(ws[k], "export" | "deriving" | "initialize") && !ws[k].starts_with('#');
                    let head = &code[..code.find(":=").unwrap_or(code.len())];
                    let mut limits = own || i.attributes.iter().any(|a| a.contains("local")) || words(head).take_while(|w| w.1 != ":").any(|w| matches!(w.1, "local" | "scoped"));
                    // what the reader has not taken for a command of its own
                    for (n, w) in words(code).skip(k + 1) {
                        let column0 = f.code[..at + n].ends_with('\n');
                        if column0 && (OURS.contains(&w) || !own && matches!(w, "local" | "scoped")) { limits = true; continue }
                        if column0 && w.starts_with(|c: char| c.is_alphabetic() || c == '_') && !GOES_ON.contains(&w) && !(i.command == Command::Meta) { return Err(format!("{} unknown command {w}", line(at + n))) }
                        if !own && SPECIAL.contains(&w) && (column0 || f.code[..at + n].trim_end_matches([' ', '\t']).ends_with('\n')) {
                            let l = f.code[at + n..].lines().next().unwrap(); let whole = l.trim_end().ends_with(" in") || l.contains(" in "); if !whole { return Err(format!("{} {w} inside a command", line(at + n))) }
                        }
                        limits |= !own && matches!(w, "local" | "scoped");
                    }
                    Some(Kind::Other(if limits { inside + 1 } else { 0 }))
                }
            };
            if let Some(kind) = kind.filter(|_| mutual == 0) { out.push(Cmd { kind, start: at, end: i.end, hidden: false }) }
        }
        for _ in 0..inside { out.push(Cmd { kind: Kind::End(vec![]), start: i.end, end: i.end, hidden: true }) }
    }
    if mutual > 0 { return Err("0 mutual not closed".into()) }
    Ok(out)
}

const DEPTH: &str = "maxRecDepth"; const DEPTH0: &str = "512";
struct Scope { opts: Opts, header: String, section: Option<usize>, limits: bool, goes: bool }
/// The state before each command: `see(command, headers from outside, options, depth)`; and which commands go, with their kind.
/// `depth`: Lean keeps `maxRecDepth` beside the scopes: every `set_option` writes it, no `end` brings the old one back.
pub fn walk(cs: &[Cmd], lib: &Opts, whole: &dyn Fn(&Cmd) -> bool, see: &mut dyn FnMut(&Cmd, &[String], &Opts, &str)) -> Result<Vec<(usize, &'static str)>, (usize, String)> {
    let mut st = vec![Scope { opts: lib.clone(), header: String::new(), section: None, limits: true, goes: false }]; let mut out = vec![];
    let deep = |o: &Opts| o.get(DEPTH).cloned().unwrap_or(DEPTH0.into()); let mut depth = deep(lib);
    for (i, c) in cs.iter().enumerate() {
        if !c.hidden { see(c, &st.iter().map(|s| s.header.clone()).collect::<Vec<_>>(), &st.last().unwrap().opts, &depth) }
        match &c.kind {
            Kind::Open { names, bare, .. } => {
                let nameless = [String::new()]; let ns = if names.is_empty() { &nameless[..] } else { names };
                for n in ns { let opts = st.last().unwrap().opts.clone(); st.push(Scope { opts, header: n.clone(), section: (*bare && ns.len() == 1).then_some(i), limits: false, goes: false }) }
            }
            Kind::End(names) => {
                let n = names.len().max(1); if n >= st.len() { return Err((c.start, "end without a scope".into())) }
                let top: Vec<&str> = st[st.len() - n..].iter().map(|s| s.header.as_str()).collect();
                if top != if names.is_empty() { vec![""] } else { names.iter().map(String::as_str).collect() } { return Err((c.start, format!("end {} closes {}", names.join("."), top.join(".")))) }
                for _ in 0..n { let s = st.pop().unwrap(); if let (Some(a), 1) = (s.section, n) { if c.hidden { if s.goes { out.push((a, "in")); out.push((i, "in")) } } else if !s.limits && whole(&cs[a]) && whole(c) { out.push((a, "section")); out.push((i, "section")) } } }
            }
            Kind::Set(n, v) => {
                let hidden = i > 0 && cs[i - 1].hidden && cs[i - 1].start == c.start; let s = st.last_mut().unwrap(); let same = depth == deep(&s.opts);
                let kind = if n.starts_with("linter.") { Some("linter") } else if s.opts.get(n) == Some(v) { Some("holds") } else { None };
                match kind { Some(k) if whole(c) && same => { out.push((i, k)); s.goes = hidden } _ => s.limits = true }
                if kind.is_some() && whole(c) && !same { out.push((i, "depth")) } // told apart below: stays
                s.opts.insert(n.clone(), v.clone()); depth = deep(&s.opts);
            }
            Kind::Other(n) => { let l = st.len(); st[l - n.min(&l)..].iter_mut().for_each(|s| s.limits = true) }
        }
    }
    // scopes that the end of the file closes are Lean's rule too; every `end` before has been compared with what it closes
    out.sort(); Ok(out)
}
