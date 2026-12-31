//! Files that declare nothing and do nothing for others: only imports, `open`, `variable`, sections, namespaces, options. After a run of `drop` none stays,
//! except those that are there by design (they declared nothing before either, and two files or more import them) and those that something outside needs.
//! Closed: a command that is not read here to its last word counts as an effect. The theorems: LoadOrder.lean, `Hollow`, next to this crate.
use crate::{loadorder, text::{blank, is_word}};
use auto_general::Res;
use std::{collections::{BTreeMap, BTreeSet, HashMap, HashSet}, fs, iter::Peekable, vec::IntoIter};

/// Commands that end with the file and take no word (after `blank`, so without the text in quotes). `later_mathlib` is gln's: `open scoped`,
/// `attribute [-simp]`, `set_option`.
const ALONE: [&str; 6] = ["later_mathlib", "p2m_open", "p2m_open_scoped", "p2m_reactivate", "module", "prelude"];
const COMMANDS: [&str; 26] = ["import", "public", "meta", "noncomputable", "section", "namespace", "end", "open", "variable", "universe", "include", "omit", "set_option", "attribute", "export", "in",
    "theorem", "lemma", "def", "abbrev", "instance", "structure", "class", "inductive", "notation", "@"];
const DECLARES: [&str; 17] = ["theorem", "lemma", "def", "abbrev", "instance", "structure", "class", "inductive", "opaque", "axiom", "example", "alias", "irreducible_def", "coinductive", "deriving", "initialize", "builtin_initialize"];

/// A word or a bracket; does it begin a line, and in the first column?
#[derive(Clone, Copy, Debug)]
struct Token<'a> {
    word: &'a str,
    line: bool,
    edge: bool,
}

type Tokens<'a> = Peekable<IntoIter<Token<'a>>>;

fn tokens(code: &str) -> Vec<Token<'_>> {
    let mut out = vec![];
    for l in code.lines() {
        let (mut line, mut at) = (true, 0);
        while let Some(skip) = l[at..].find(|c: char| !c.is_whitespace()) {
            let edge = line && skip == 0;
            at += skip;
            let c = l[at..].chars().next().unwrap_or(' ');
            let end = if "()[]{}⦃⦄,@".contains(c) { at + c.len_utf8() } else { l[at..].find(|c: char| c.is_whitespace() || "()[]{}⦃⦄,@".contains(c)).map_or(l.len(), |e| at + e) };
            out.push(Token { word: &l[at..end], line, edge });
            (at, line) = (end, false);
        }
    }
    out
}

fn is_name(w: &str) -> bool {
    w.starts_with(|c: char| c.is_alphabetic() || c == '_' || c == '«') && !COMMANDS.contains(&w) && !ALONE.contains(&w)
}

/// A name that belongs to the command before it.
fn name<'a>(t: &mut Tokens<'a>) -> Option<&'a str> {
    t.next_if(|t| !t.edge && is_name(t.word)).map(|t| t.word)
}

fn names(t: &mut Tokens) -> bool {
    let mut any = false;
    while name(t).is_some() { any = true }
    any
}

/// A bracket with all that is in it, if one comes.
fn group(t: &mut Tokens) -> bool {
    let mut open = vec![];
    if !t.peek().is_some_and(|t| !t.edge && "([{⦃".contains(t.word)) { return false }
    for x in t.by_ref() {
        match x.word {
            "(" | "[" | "{" | "⦃" => open.push(x.word),
            ")" | "]" | "}" | "⦄" => {
                if !matches!((open.pop(), x.word), (Some("("), ")") | (Some("["), "]") | (Some("{"), "}") | (Some("⦃"), "⦄")) { return false }
                if open.is_empty() { return true }
            }
            _ => {}
        }
    }
    false
}

/// Reads one command; false: it is none of those that do nothing for others.
fn free(t: &mut Tokens) -> bool {
    let Some(first) = t.next() else { return true };
    let mut word = first.word;
    if word == "@" {
        // `@[expose] public section`
        let shown = |t: &mut Tokens, w: &str| t.next_if(|x| x.word == w).is_some();
        if !(shown(t, "[") && shown(t, "expose") && shown(t, "]")) { return false }
        word = "public";
        if !shown(t, word) { return false }
    }
    while matches!(word, "public" | "meta" | "noncomputable") {
        let Some(next) = t.next_if(|x| matches!(x.word, "meta" | "noncomputable" | "section" | "import")) else { return false };
        word = next.word;
    }
    match word {
        w if ALONE.contains(&w) => true,
        "import" => {
            // `all` is a word of its own here
            let one = name(t);
            one.is_some() && (one != Some("all") || name(t).is_some())
        }
        "section" | "end" => {
            t.next_if(|x| !x.line && is_name(x.word));
            true
        }
        "namespace" => name(t).is_some(),
        "universe" => names(t),
        "variable" | "include" | "omit" => {
            let mut any = false;
            while group(t) || word != "variable" && name(t).is_some() { any = true }
            any
        }
        "set_option" => name(t).is_some() && t.next_if(|x| !x.edge && (matches!(x.word, "true" | "false") || x.word.bytes().all(|b| b.is_ascii_digit()))).is_some(),
        "open" => {
            let mut any = false;
            // a word on the next line that is no namespace by its first letter could be a command
            while let Some(x) = t.next_if(|x| !x.edge && (is_name(x.word) && !(x.line && x.word.starts_with(|c: char| c.is_lowercase() || c == '_')) || any && matches!(x.word, "→" | ","))) {
                any |= !matches!(x.word, "scoped" | "hiding" | "renaming");
                if t.peek().is_some_and(|x| x.word == "(") && !group(t) { return false }
            }
            any
        }
        "attribute" => {
            // every one of them only for this file
            if t.next_if(|x| x.word == "[").is_none() { return false }
            let (mut start, mut deep) = (true, 1);
            while deep > 0 {
                let Some(x) = t.next() else { return false };
                match x.word {
                    "[" | "(" | "{" => deep += 1,
                    "]" | ")" | "}" => deep -= 1,
                    "," if deep == 1 => { start = true; continue }
                    w if start && w != "local" && !w.starts_with('-') => return false,
                    _ => {}
                }
                start = false;
            }
            names(t);
            true
        }
        "local" => {
            // `local notation "x" => y`: one line, and one more after a `=>` at the end; what is made for it has a name nobody can write
            if t.next_if(|x| !x.line && matches!(x.word.split(':').next().unwrap_or(""), "notation" | "infix" | "infixl" | "infixr" | "prefix" | "postfix")).is_none() { return false }
            let mut last = "";
            while let Some(x) = t.next_if(|x| !COMMANDS[..22].contains(&x.word) && (!x.line || !x.edge && last == "=>")) { last = x.word }
            last != "=>" && !last.is_empty()
        }
        _ => false,
    }
}

/// The first command of the text that can do something for other files, by its first words.
pub fn effect(text: &str) -> Option<String> {
    let code = blank(text);
    let mut t = tokens(&code).into_iter().peekable();
    while let Some(first) = t.peek().copied() {
        let from = t.clone();
        if !free(&mut t) || t.peek().is_some_and(|x| x.word == "in") {
            return Some(if first.word == "@" || t.peek().is_some_and(|x| x.word == "in") { from.take(4).map(|x| x.word).collect::<Vec<_>>().join(" ") } else { first.word.into() });
        }
    }
    None
}

/// Nothing is left that another file could mean, except the names of its namespaces: these `opens.rs` takes away where they are opened.
pub fn empty(text: &str) -> bool {
    effect(text).is_none()
}

/// Does a line of it begin with a declaration, whatever stands before it?
pub(crate) fn declares(text: &str) -> bool {
    blank(text).lines().any(|l| l.split(|c: char| !is_word(c)).any(|w| DECLARES.contains(&w)) && !l.trim_start().starts_with("attribute"))
}

/// The modules that a lakefile names: they can be what is built.
pub fn roots(top: &str) -> HashSet<String> {
    let text = ["lakefile.toml", "lakefile.lean"].iter().filter_map(|f| fs::read_to_string(format!("{top}/{f}")).ok()).collect::<String>();
    text.split(|c: char| !(is_word(c) || ".«»'".contains(c))).filter(|w| !w.is_empty()).map(|w| w.replace(['«', '»'], "")).collect()
}

/// Of the files `design`, that declared nothing before the run, those that go with `gone`: fewer than two files that stay would import them, or
/// they would import nothing. One that goes can only lower the number for the others, so the order does not matter and it ends (LoadOrder.lean, `few_stays`, `rounds`).
pub fn needless(design: &BTreeSet<String>, gone: &HashSet<String>, imports: &HashMap<String, Vec<String>>) -> BTreeSet<String> {
    let mut users = HashMap::<&str, Vec<&str>>::new();
    imports.iter().for_each(|(u, l)| l.iter().for_each(|i| users.entry(i).or_default().push(u)));
    let (mut all, mut out) = (gone.clone(), BTreeSet::new());
    loop {
        // an import of a file that goes comes to those that imported that file
        let few = |m: &str| {
            let (mut todo, mut seen, mut stay) = (vec![m], HashSet::new(), 0);
            while let Some(x) = todo.pop() {
                for u in users.get(x).into_iter().flatten().filter(|u| seen.insert(**u)) {
                    if all.contains(*u) { todo.push(u) } else { stay += 1 }
                    if stay > 1 { return false }
                }
            }
            true
        };
        let bare = |m: &str| {
            let (mut todo, mut seen) = (vec![m], HashSet::new());
            while let Some(x) = todo.pop() {
                for i in imports.get(x).into_iter().flatten().filter(|i| seen.insert(i.as_str())) {
                    if !all.contains(i) { return false }
                    todo.push(i);
                }
            }
            true
        };
        let now: Vec<&String> = design.iter().filter(|m| !all.contains(*m) && (few(m) || bare(m))).collect();
        if now.is_empty() { return out }
        out.extend(now.iter().map(|m| m.to_string()));
        let now: Vec<String> = now.into_iter().cloned().collect();
        all.extend(now);
    }
}

/// What stays though it declares nothing (file, why), and what must not: with `LEFT`. `texts`: every file that stays, as it is after the run.
/// `design`: declared nothing before; `held`: why a file stays for something outside.
pub fn left<'a>(texts: impl Iterator<Item = (&'a str, &'a str, &'a str)> + Clone, design: &BTreeSet<String>, held: impl Fn(&str, &str) -> Option<String>) -> BTreeMap<String, String> {
    let mut users = HashMap::<String, usize>::new();
    texts.clone().for_each(|x| loadorder::header(x.2).1.iter().map(|i| i.module()).collect::<HashSet<_>>().into_iter().for_each(|i| *users.entry(i).or_default() += 1));
    texts.filter_map(|(module, file, text)| {
        let n = users.get(module).copied().unwrap_or(0);
        let why = match effect(text) {
            Some(_) if declares(text) => return None,
            Some(e) => format!("declares nothing, but does something: {e}"),
            None => held(module, file).unwrap_or_else(|| if n > 1 && design.contains(module) { format!("by design: {n} files import it") } else { format!("LEFT: {n} files import it") }),
        };
        Some((file.to_string(), why))
    }).collect()
}

/// `auto hollow TREE`: the files of any tree that declare nothing, each with its reason, its lines and the number of files that import it.
pub fn command(top: &str) -> Res {
    let files = files(top)?;
    let (roots, lines): (_, HashMap<&str, usize>) = (roots(top), files.iter().map(|x| (x.1.as_str(), x.2.lines().count())).collect());
    let design = files.iter().map(|x| x.0.clone()).collect();
    let found = left(files.iter().map(|x| (x.0.as_str(), x.1.as_str(), x.2.as_str())), &design, |m, _| roots.contains(m).then(|| "the lakefile names it".into()));
    let mut kinds = BTreeMap::<String, (usize, usize)>::new();
    for (f, why) in &found {
        println!("{f}\t{}\t{why}", lines[f.as_str()]);
        let k = kinds.entry(why.split(": ").next().unwrap_or("").into()).or_default();
        *k = (k.0 + 1, k.1 + lines[f.as_str()]);
    }
    eprintln!("{} files, {} declare nothing: {kinds:?} (files, lines)", files.len(), found.len());
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn nothing_is_left() {
        for t in ["noncomputable section\nend\n", "import A\nnamespace X\nopen Y\n  Z\n-- theorem\nend X\n", "module\npublic import all A.b\n@[expose] public section\nend\n", "later_mathlib\nopen A B (x y) hiding c\nopen scoped Real\n",
            "variable {x : A} (y : B := by simp)\n  [C x]\nvariable (𝓖)\ninclude y in_z\nomit [C x]\n", "universe u v\nset_option maxHeartbeats 400 \n", "attribute [-simp] a.b\nattribute [local simp, local instance 100] c\n  d\nend A.B\n",
            "p2m_open \"A B~c\"\np2m_reactivate \"X\"\n", "/- theorem -/\nopen A renaming b → c, d → e\n", "section A\n  open B\n  variable [C]\nend A\n", "local notation \"x\" => f y\nlocal infixl:50 \" + \" =>\n  g\nopen A\n", ""] {
            assert_eq!(effect(t), None, "{t}");
        }
    }

    #[test]
    fn something_is_left() {
        for (t, e) in [("noncomputable def x := 1\n", "noncomputable"), ("public noncomputable def x := 1\n", "public"), ("import A\ntheorem x : y := z\n", "theorem"), ("open X in\ntheorem", "open X in theorem"), ("  theorem x", "theorem"),
            ("attribute [simp] a\n", "attribute"), ("attribute [local simp, instance] a\n", "attribute"), ("export A (b)\n", "export"), ("p2m_export \"A\" \"b\"\n", "p2m_export"), ("p2m_ns \"A\"\n", "p2m_ns"), ("open A\nfoo\n", "foo"),
            ("open A\n  foo\n", "foo"), ("local notation \"x\" => y\n  foo\n", "foo"), ("local notation \"x\" =>\ntheorem x", "local"), ("local instance : A := b\n", "local"), ("local notation3 \"x\" => y\n", "local"), ("scoped notation \"x\" => y\n", "scoped"), ("section\n  syntax \"a\" : term\nend", "syntax"), ("@[simp] theorem x", "@ [ simp ]"), ("variable (x : A\n", "variable"),
            ("run_cmd f\n", "run_cmd"), ("#eval 1\n", "#eval"), ("set_option a \"b\"\n", "set_option"), ("variable (x) in\n@[simp] theorem", "variable ( x )")] {
            assert_eq!(effect(t).as_deref(), Some(e), "{t}");
        }
    }

    #[test]
    fn those_by_design() {
        let imports: HashMap<String, Vec<String>> = [("F", "A B"), ("U", "F"), ("V", "F"), ("G", "A"), ("W", "G"), ("H", "F G"), ("E", ""), ("X", "E"), ("Y", "E"), ("K", "G"), ("L", "K"), ("M", "K")]
            .map(|(m, l)| (m.into(), l.split_whitespace().map(String::from).collect())).into();
        let design: BTreeSet<String> = ["F", "G", "H", "E", "K"].map(String::from).into();
        let go = |gone: &[&str]| needless(&design, &gone.iter().map(|x| x.to_string()).collect(), &imports).into_iter().collect::<Vec<_>>().join(" ");
        // H has no user, so it goes; G keeps W and K. E imports nothing.
        assert_eq!(go(&[]), "E H");
        // F loses V and H; K goes with M, and L takes its place as a user of G
        assert_eq!(go(&["V", "M"]), "E F H K");
        // a file that goes hands its import on: L and M now need G
        assert_eq!(go(&["K", "W"]), "E H");
    }
}

/// Every file of a tree: module, path, text.
pub fn files(top: &str) -> Res<Vec<(String, String, String)>> {
    fn walk(top: &str, at: &str, out: &mut Vec<(String, String, String)>) -> Res {
        for f in fs::read_dir(format!("{top}/{at}"))?.flatten() {
            let (n, dir) = (f.file_name().to_string_lossy().into_owned(), f.file_type()?.is_dir());
            if dir {
                if !crate::text::apart(&format!("{top}/{at}{n}")) { walk(top, &format!("{at}{n}/"), out)? }
            } else if let Some(m) = n.strip_suffix(".lean").filter(|_| !dir) {
                out.push((format!("{at}{m}").replace('/', "."), format!("{at}{n}"), fs::read_to_string(f.path())?));
            }
        }
        Ok(())
    }
    let mut files = vec![];
    walk(top, "", &mut files)?;
    Ok(files)
}
