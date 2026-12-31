//! `drop` with its finds from a list instead of from compiled files: `list` in config.json, the table `declarations.tsv` of
//! tool/export. Over all files of the tree at once, so a chain that crosses folders goes as a whole; nothing is compiled before. What files
//! outside the tree name is held, with all that it names (closing.rs).
use crate::{closing::{Closing, Only}, direct::{Held, word_place}, text::*, tree::{Direct, Tree}};
use auto_general::{Res, edit::{Edit, Place}};
use serde::{Deserialize, Serialize};
use std::{borrow::Cow, collections::{BTreeMap, BTreeSet, HashMap, HashSet}};

/// Module -> the modules it imports, also those of other packages.
pub type Imports = HashMap<String, Vec<String>>;

/// The list is of an older text.
pub const MOVED: &str = "not at the place the list says";

/// A row of the list.
pub struct Row<'a> {
    pub file: &'a str,
    pub first: usize,
    pub last: usize,
    pub kind: &'a str,
    /// More than one: with a space between. An instance or example without a name: `line N`, with N its first line.
    pub name: Cow<'a, str>,
    pub status: &'a str,
}

/// What a list can ask to delete though it has no name; only one by one (`only`: file, `line N`), never by its folder.
const UNNAMED: [&str; 2] = ["instance", "example"];

/// Is this the name of one without a name?
pub fn unnamed(name: &str) -> bool {
    name.strip_prefix("line ").is_some_and(|n| n.parse::<usize>().is_ok())
}

/// `text[start..end]` is one whole command of this kind that has no name.
fn stands(text: &str, start: usize, end: usize, kind: &str) -> bool {
    const HEADS: [&str; 11] = ["def", "abbrev", "structure", "class", "inductive", "instance", "opaque", "theorem", "lemma", "example", "axiom"];
    let code = blank(text);
    let own = &code[start..end];
    let mut heads = words(own).filter(|(i, w)| HEADS.contains(w) && !own[..*i].ends_with(['.', '\'']));
    let Some((at, _)) = heads.next().filter(|h| h.1 == kind) else { return false };
    let mut rest = own[at + kind.len()..].trim_start();
    if let Some(r) = rest.strip_prefix("(priority") {
        rest = r.split_once(')').map_or("", |x| x.1.trim_start());
    }
    let next = |t: &str| t.lines().find(|l| !l.trim().is_empty()).is_none_or(|l| !l.starts_with([' ', '\t']));
    rest.starts_with([':', '(', '[', '{', '⦃']) && next(code[end..].trim_start_matches('\n')) && !heads.any(|h| own[..h.0].ends_with('\n'))
}

/// block, file, first line, last line, kind, name(s), status, ...
pub fn rows<'a>(table: &'a str, path: &str) -> Res<Vec<Row<'a>>> {
    let one = |l: &'a str| {
        let mut w = l.split('\t').skip(1);
        let (file, first, last, kind, name, status) = (w.next()?, w.next()?.parse().ok()?, w.next()?.parse().ok()?, w.next()?, w.next()?, w.next()?);
        let name = if name.is_empty() && UNNAMED.contains(&kind) { format!("line {first}").into() } else { name.into() };
        Some(Row { file, first, last, kind, name, status })
    };
    table.lines().map(|l| one(l).ok_or_else(|| format!("{path}: {l}").into())).collect()
}

/// The end of a declaration with its `deriving`: where that stands in the first column, also below blank lines, the list ends before it.
/// `deriving instance .. for X` is a command of its own.
fn with_deriving(text: &str, end: usize) -> usize {
    let from = text.len() - text[end..].trim_start().len();
    let mut words = text[from..].split_whitespace();
    if words.next() != Some("deriving") || matches!(words.next(), Some("instance" | "noncomputable")) {
        return end;
    }
    let mut to = from;
    for line in text[from..].split_inclusive('\n') {
        if to > from && !line.starts_with([' ', '\t']) && !text[..to].trim_end().ends_with(',') || line.trim().is_empty() {
            break;
        }
        to += line.len();
    }
    from + text[from..to].trim_end().len()
}

impl Row<'_> {
    /// Without `also` and `needs`.
    pub fn edit(&self, text: &str) -> Result<Edit, Held> {
        let line = |n: usize| if n == 0 { Some(0) } else { text.match_indices('\n').nth(n - 1).map(|x| x.0 + 1) };
        let start = line(self.first - 1).unwrap_or(text.len());
        let end = with_deriving(text, line(self.last).map_or(text.len(), |e| e - 1).max(start));
        let names: Vec<String> = self.name.split(' ').map(String::from).collect();
        // The list is of an older text when the name is not there.
        let there = if unnamed(&self.name) { stands(text, start, end, self.kind) } else { names.iter().all(|n| text[start..end].contains(n.rsplit('.').next().unwrap_or(n))) };
        if !there {
            return Err(Held { file: self.file.into(), start: start.min(text.len()), name: self.name.to_string(), why: MOVED.into() });
        }
        let (start, end) = (with_prefix(text, start), with_blank_lines(text, end));
        Ok(Edit { file: self.file.into(), start, end, id: self.name.to_string(), names, lines: text[start..end].matches('\n').count(), ..Default::default() })
    }
}

/// The lines, from 1, with a command that loses a word, or goes, with a declaration that it names.
pub fn exported_lines(text: &str) -> BTreeSet<usize> {
    let words = exported(text).into_iter().flat_map(|x| x.1).chain(aliased(text).into_iter().map(|x| x.1));
    words.map(|w| text[..w.start].matches('\n').count() + 1).collect()
}

/// What the rest of the repository means for the files of the tree.
#[derive(Default, Serialize, Deserialize)]
pub struct Files {
    /// Stay though they become empty: a file that is not in the tree, or not compiled there, imports them.
    pub stay: BTreeSet<String>,
    /// Not compiled: something they import is not in the tree. They do not change.
    pub light: BTreeSet<String>,
    /// Modules that declared nothing before the run, and those of them that go with it (hollow.rs).
    #[serde(default)]
    pub design: BTreeSet<String>,
    #[serde(default)]
    pub needless: BTreeSet<String>,
}

/// The edits, and those left alone.
pub fn edits(tree: &Tree, d: &Direct, list: &str, inside: &BTreeSet<String>) -> Res<(Vec<Edit>, Vec<Held>, Files)> {
    let texts: BTreeMap<String, String> = tree.modules().into_values().map(|f| Ok((f.clone(), tree.read(&f)?))).collect::<Res<_>>()?;
    let only = Only::read(d)?;
    let changed = crate::rows::changed(tree, list)?;
    let wants = |file: &str, name: &str| texts.contains_key(file) && !changed.contains(file) && d.within(file) && (inside.is_empty() || inside.contains(file)) && only.has(file, name);
    let closing = Closing::read(d, list, |r| wants(r.file, &r.name), |f| texts.get(f).cloned())?;
    let on: BTreeSet<usize> = (0..closing.all.len()).filter(|&i| wants(&closing.all[i].edit.file, &closing.all[i].edit.id)).collect();
    let there: HashSet<&str> = texts.keys().map(String::as_str).collect();
    let light: BTreeSet<String> = closing.light(&there).into_iter().map(|f| closing.file(f).to_string()).collect();
    let no = closing.hold(&on, |f| there.contains(closing.file(f)) && !light.contains(closing.file(f)));
    let mut held: Vec<Held> = closing.old.iter().filter(|h| wants(&h.file, &h.name)).cloned().collect();
    held.extend(no.iter().map(|(&i, why)| {
        let e = &closing.all[i].edit;
        Held { file: e.file.clone(), start: e.start, name: e.id.clone(), why: why.clone() }
    }));
    let go: Vec<usize> = on.iter().copied().filter(|i| !no.contains_key(i)).collect();
    let mut out: Vec<Edit> = go.iter().map(|&i| closing.all[i].edit.clone()).collect();
    let edited: BTreeSet<&String> = out.iter().map(|e| &e.file).collect();
    // only what is compiled may change: an emptied file also stays for one that is in the tree and cannot be compiled there
    let compiled: HashSet<&str> = there.iter().copied().filter(|f| !light.contains(*f)).collect();
    let away = d.away()?;
    let stay = edited.into_iter().chain(&away).filter(|f| closing.imported_outside(f, &compiled).is_some()).cloned().collect();
    // What a declaration names must come back with it; the last part of the name is enough here.
    let mut last = HashMap::<String, Vec<usize>>::new();
    let mut whole = HashMap::<String, Vec<usize>>::new(); // one full name, several declarations: private ones, and files that never meet
    // one without a name is `line N` in the list; no text means it by that
    for (i, n) in out.iter().enumerate().filter(|x| !unnamed(&x.1.id)).flat_map(|(i, e)| e.names.iter().map(move |n| (i, n))) {
        last.entry(n.rsplit('.').next().unwrap_or(n).into()).or_default().push(i);
        whole.entry(n.clone()).or_default().push(i);
    }
    let needs: Vec<BTreeSet<usize>> = if let Some(path) = &d.needs { given_needs(&out, path)? } else { out.iter().enumerate().map(|(i, e)| {
        tokens(&texts[&e.file][e.start..e.end]).flat_map(|t| t.split('.')).filter_map(|t| last.get(t)).flatten().copied().filter(|j| *j != i).collect()
    }).collect() };
    let ids: Vec<String> = out.iter().map(Edit::label).collect();
    out.iter_mut().zip(needs).for_each(|(e, n)| e.needs = n.into_iter().map(|j| ids[j].clone()).collect());
    for (file, text) in &texts {
        // a file sees at most one of them (Lean refuses a second one)
        let meant = |n: &str| whole.get(n).into_iter().flatten().copied().find(|&i| closing.seen(go[i], file));
        for (ns, words) in exported(text) {
            for w in words {
                if let Some(i) = meant(&format!("{ns}.{}", &text[w.clone()])) {
                    out[i].also.push(word_place(text, file, w.start, w.end));
                }
            }
        }
        for (name, w) in aliased(text) {
            if let Some(i) = meant(name) {
                out[i].also.push(Place { file: file.clone(), start: w.start, end: w.end, put: String::new() });
            }
        }
    }
    Ok((out, held, Files { stay, light, ..Default::default() }))
}

/// For each edit those that come back with it, from the file `needs`.
fn given_needs(edits: &[Edit], path: &str) -> Res<Vec<BTreeSet<usize>>> {
    let at: HashMap<String, usize> = edits.iter().enumerate().map(|(i, e)| (e.label(), i)).collect();
    let mut out = vec![BTreeSet::new(); edits.len()];
    for l in std::fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?.lines() {
        let (mid, _) = l.match_indices('\t').nth(1).ok_or_else(|| format!("{path}: {l}"))?;
        if let (Some(&a), Some(&b)) = (at.get(&l[..mid]), at.get(&l[mid + 1..])) {
            out[a].insert(b);
        }
    }
    Ok(out)
}

pub fn imports(text: &str) -> Vec<String> {
    crate::loadorder::header(text).1.iter().map(|i| i.module()).collect()
}
