//! Who outside a block of files can use it: every name that occurs in a file which imports the block and is not compiled with
//! it, and the frozen statements. Read as text, so it holds too much rather than too little.
use crate::{text::*, tree::Direct};
use auto_general::{Res, store};
use std::{collections::{BTreeSet, HashMap, HashSet}, fs};

pub struct Outside {
    /// Last part of a name -> the names written with it in outside files, each with the namespaces that such a file opens or is in
    /// (`a.b c`), and the lines; a file with neither does not come.
    names: HashMap<String, Vec<(String, usize, Vec<usize>)>>,
    /// The second part of those above: every name in it, and what that begins with.
    open: Vec<HashSet<String>>,
    /// The namespaces named there, as written.
    spaces: HashSet<String>,
    /// Parts of our names between dots, with the files (by number) where each stands, comments included.
    parts: HashMap<String, Vec<usize>>,
    lines: HashSet<String>,
    defined: HashSet<String>,
    second: Second,
}

/// Name of a declaration -> the other names that commands of the block give it (`export`, `p2m_export`, `p2m_alias`). With a dot at the end
/// of both (`p2m_export_all`): everything that begins so. Lean's `alias` is not here: it makes a declaration of its own.
pub type Second = HashMap<String, BTreeSet<String>>;

const DEFINING: [&str; 7] = ["def", "abbrev", "structure", "class", "inductive", "instance", "opaque"];

/// The keyword and the name behind it, of the first declaration in `text`.
pub fn heading(text: &str) -> Option<(&str, &str)> {
    let kinds = [&DEFINING[..], &["theorem", "lemma"]].concat();
    let (at, kind) = words(text).find(|(i, w)| kinds.contains(w) && !text[..*i].ends_with(['.', '\'']))?;
    Some((kind, text[at + kind.len()..].trim_start().split(|c: char| c.is_whitespace() || ":({[".contains(c)).next()?))
}

impl Outside {
    /// `compiled`: the modules that are compiled with the block; `ours`: the names of its declarations.
    pub fn read(state: &str, d: &Direct, compiled: &BTreeSet<&str>, ours: &[&str], second: Second) -> Res<Outside> {
        let end = |n: &str| n.rsplit('.').next().unwrap_or(n).to_string();
        let given: BTreeSet<String> = second.values().flatten().map(|n| end(n)).collect();
        let (path, hash) = (format!("{state}/outside.json"), format!("spaces, names, parts {} {}{}", compiled.len(), d.also.iter().map(|f| format!("{f} ")).collect::<String>(), given.iter().cloned().collect::<Vec<_>>().join(" ")));
        let files = match store::read::<(String, Vec<Names>)>(&path) {
            Ok((h, names)) if h == hash => names,
            _ => {
                let pieces = ours.iter().flat_map(|n| public(n).split('.')).collect();
                let ends = ours.iter().map(|n| public(n).rsplit('.').next().unwrap_or(n)).chain(given.iter().map(String::as_str)).collect();
                let whole = Whole::read(d)?;
                let block = (0..whole.files.len()).filter(|&i| d.here(&whole.files[i]));
                let above: Vec<String> = whole.above(block).into_iter().map(|i| whole.files[i].clone()).filter(|f| !compiled.contains(module(f).as_str())).collect();
                let names = in_parts(&above, |f| Ok(names(&whole.text(f)?, &ends, &pieces)))?;
                store::write(&path, &(hash, &names))?;
                names
            }
        };
        Outside::of(d, files, second)
    }

    /// From what `names` found in each file; the numbers of the files are places in this list.
    pub fn of(d: &Direct, files: Vec<Names>, second: Second) -> Res<Outside> {
        let end = |n: &str| n.rsplit('.').next().unwrap_or(n).to_string();
        let frozen = d.frozen.as_ref().map_or(Ok(String::new()), |f| fs::read_to_string(format!("{}/{f}", d.whole)).map_err(|e| format!("{f}: {e}")))?;
        let heads = || frozen.lines().filter(|l| !l.starts_with([' ', '\t'])).filter_map(|l| Some((l, heading(l)?)));
        let mut spaces = HashSet::new();
        files.iter().for_each(|(s, n, _)| spaces.extend(s.iter().cloned().chain(n.keys().flat_map(|n| prefixes(n).skip(1)).map(String::from))));
        let (mut names, mut parts) = (HashMap::<String, Vec<(String, usize, Vec<usize>)>>::new(), HashMap::<String, Vec<usize>>::new());
        let open = files.iter().map(|(s, ..)| s.iter().flat_map(|s| prefixes(s)).map(String::from).collect()).collect();
        for (i, (_, written, has)) in files.into_iter().enumerate() {
            has.into_iter().for_each(|p| parts.entry(p).or_default().push(i));
            written.into_iter().for_each(|(n, lines)| names.entry(end(&n)).or_default().push((n, i, lines)));
        }
        Ok(Outside {
            names,
            parts,
            open,
            spaces,
            lines: heads().map(|x| x.0.trim().to_string()).collect(),
            defined: heads().filter(|x| DEFINING.contains(&x.1.0) && !x.1.1.is_empty()).map(|x| end(x.1.1)).collect(),
            second,
        })
    }

    /// Can an outside file mean it, by its own name or by one that the block gives it? Then it stays.
    pub fn uses(&self, name: &str) -> bool {
        !self.places(name).is_empty()
    }

    /// Where: files and lines.
    pub fn places(&self, name: &str) -> Vec<(usize, &[usize])> {
        let own = public(name);
        let begins = prefixes(own).skip(1).filter_map(|p| Some((p, self.second.get(&format!("{p}."))?))).flat_map(|(p, new)| new.iter().map(move |n| format!("{n}{}", &own[p.len() + 1..])));
        let mut out = self.names(name);
        self.second.get(own).into_iter().flatten().cloned().chain(begins).for_each(|n| out.extend(self.names(&n)));
        out
    }

    /// Where an outside file can mean this name: written in full, or shorter where its namespace is opened, or behind a value (`h.foo`) of a
    /// type `T` that some file names.
    fn names(&self, name: &str) -> Vec<(usize, &[usize])> {
        if name.starts_with("_private.") {
            return vec![];
        }
        let last = name.rsplit('.').next().unwrap_or(name);
        let open = |space: &str, file: usize| space.is_empty() || std::iter::successors(Some(space), |s| s.split_once('.').map(|x| x.1)).any(|s| self.open[file].contains(s));
        let (mut found, mut value) = (vec![], vec![]);
        for (written, file, lines) in self.names.get(last).into_iter().flatten() {
            let short = written.trim_start_matches("_root_.");
            match name.strip_suffix(short) {
                Some(space) if open(space.trim_end_matches('.'), *file) => found.push((*file, &lines[..])),
                None if short.contains('.') => value.push((*file, &lines[..])),
                _ => {}
            }
        }
        if !value.is_empty() && name.rsplit_once('.').is_some_and(|(ty, _)| !self.names(ty).is_empty()) {
            found.extend(value);
        }
        found
    }

    /// The last part of the name stands in a file outside, whatever it means there.
    pub fn has_last(&self, name: &str) -> bool {
        self.parts.contains_key(public(name).rsplit('.').next().unwrap_or(name))
    }

    /// One file outside has every part of the name. Enough where nothing gives it another name (`p2m_export`, `p2m_alias`).
    pub fn spells(&self, name: &str) -> bool {
        let mut parts = public(name).split('.').map(|p| self.parts.get(p).map_or(&[][..], |f| f));
        let first = parts.next().unwrap_or_default();
        let rest: Vec<_> = parts.collect();
        first.iter().any(|f| rest.iter().all(|r| r.contains(f)))
    }

    /// Does an outside file name this namespace?
    pub fn opens(&self, space: &str) -> bool {
        std::iter::successors(Some(space), |s| s.split_once('.').map(|x| x.1)).any(|s| self.spaces.contains(s))
    }

    /// The same line stands in the frozen file, or a definition has the name of one there (only the last part of it, if `hidden` is false:
    /// a copy under a namespace that no outside file names is none of them).
    pub fn frozen(&self, code: &str, hidden: bool) -> bool {
        code.lines().any(|l| self.lines.contains(l.trim()))
            || !hidden && heading(code).is_some_and(|(k, n)| DEFINING.contains(&k) && self.defined.contains(n.rsplit('.').next().unwrap_or(n)))
    }
}

/// Of a file: the names on lines `open`, `namespace`, ..; the names that end like a declaration of ours, with their lines (from 1); the parts
/// of names of ours.
pub type Names = (BTreeSet<String>, HashMap<String, Vec<usize>>, HashSet<String>);

/// All Lean files of the repository, and who imports whom.
pub struct Whole {
    pub top: String,
    pub files: Vec<String>,
    pub index: HashMap<String, usize>,
    /// Those of the repository only.
    pub imports: Vec<Vec<usize>>,
    pub users: Vec<Vec<usize>>,
}

impl Whole {
    pub fn read(d: &Direct) -> Res<Whole> {
        fn walk(top: &str, at: String, out: &mut Vec<String>) {
            for f in fs::read_dir(format!("{top}/{at}")).unwrap_or_else(|e| panic!("{top}/{at}: {e}")).map(|f| f.unwrap_or_else(|e| panic!("{top}/{at}: {e}"))) {
                let name = f.file_name().to_string_lossy().into_owned();
                let path = if at.is_empty() { name.clone() } else { format!("{at}/{name}") };
                match f.file_type() {
                    Ok(t) if t.is_dir() => if !apart(&format!("{top}/{path}")) { walk(top, path, out) },
                    Ok(t) if t.is_file() && name.ends_with(".lean") => out.push(path),
                    _ => {}
                }
            }
        }
        let mut whole = Whole { top: d.whole.clone(), files: vec![], index: HashMap::new(), imports: vec![], users: vec![] };
        walk(&d.whole, String::new(), &mut whole.files);
        let modules: HashMap<String, usize> = whole.files.iter().enumerate().map(|(i, f)| (module(f), i)).collect();
        whole.index = whole.files.iter().enumerate().map(|(i, f)| (f.clone(), i)).collect();
        whole.imports = in_parts(&whole.files, |f| Ok(whole.text(f)?.lines().filter_map(import).filter_map(|m| modules.get(m).copied()).collect()))?;
        whole.users = vec![vec![]; whole.files.len()];
        whole.imports.iter().enumerate().for_each(|(i, q)| q.iter().for_each(|m| whole.users[*m].push(i)));
        Ok(whole)
    }

    pub fn text(&self, file: &str) -> Result<String, String> {
        fs::read_to_string(format!("{}/{file}", self.top)).map_err(|e| format!("{file}: {e}"))
    }

    /// These and all that see them.
    pub fn above(&self, of: impl Iterator<Item = usize>) -> BTreeSet<usize> {
        reach(&self.users, of)
    }

    /// These and all that they see.
    pub fn below(&self, of: impl Iterator<Item = usize>) -> BTreeSet<usize> {
        reach(&self.imports, of)
    }
}

fn reach(next: &[Vec<usize>], of: impl Iterator<Item = usize>) -> BTreeSet<usize> {
    let mut out: BTreeSet<usize> = of.collect();
    let mut todo: Vec<usize> = out.iter().copied().collect();
    while let Some(i) = todo.pop() {
        todo.extend(next[i].iter().copied().filter(|&u| out.insert(u)));
    }
    out
}

fn module(file: &str) -> String {
    file.trim_end_matches(".lean").replace('/', ".")
}

/// `ours`: last parts of names that are looked for; `pieces`: parts of them.
pub fn names(text: &str, ours: &HashSet<&str>, pieces: &HashSet<&str>) -> Names {
    // names stand between quotation marks behind gln's own commands
    let code: String = blank(text).lines().zip(text.lines()).map(|(b, t)| format!("{}\n", if t.starts_with("p2m_") { t } else { b })).collect();
    let (mut spaces, mut open, mut found) = (BTreeSet::new(), false, HashMap::<String, Vec<usize>>::new());
    for (i, l) in code.lines().enumerate() {
        // `def A.b` opens `A` for its own text
        spaces.extend(heading(l).and_then(|(_, n)| n.rsplit_once('.')).map(|x| x.0.to_string()));
        open = words(l).any(|w| matches!(w.1, "open" | "namespace" | "p2m_open" | "p2m_open_scoped" | "export" | "p2m_export" | "p2m_export_all" | "p2m_alias")) || open && l.starts_with([' ', '\t']);
        spaces.extend(tokens(l).filter(|t| open && !matches!(*t, "open" | "namespace" | "in" | "scoped" | "export")).map(String::from));
        for t in tokens(l).flat_map(prefixes).filter(|t| ours.contains(t.rsplit('.').next().unwrap_or(t))) {
            match found.get_mut(t) {
                Some(lines) => lines.push(i + 1),
                None => _ = found.insert(t.into(), vec![i + 1]),
            }
        }
    }
    let parts = tokens(text).flat_map(|t| t.split('.')).filter(|p| pieces.contains(p)).map(String::from).collect();
    (spaces, found, parts)
}

/// The module that a line imports.
pub fn import(line: &str) -> Option<&str> {
    let mut words = line.split_whitespace().filter(|w| !matches!(*w, "public" | "meta" | "all"));
    (words.next() == Some("import")).then(|| words.next()).flatten()
}

/// `f` of every item, on four threads.
pub fn in_parts<I: Sync, T: Send>(items: &[I], f: impl Fn(&I) -> Result<T, String> + Sync) -> Res<Vec<T>> {
    let f = &f;
    let parts = std::thread::scope(|s| {
        let running: Vec<_> = items.chunks(items.len() / 4 + 1).map(|part| s.spawn(move || part.iter().map(f).collect::<Result<Vec<T>, String>>())).collect();
        running.into_iter().map(|r| r.join().unwrap_or_else(|_| Err("a thread that reads files broke off".into()))).collect::<Result<Vec<_>, _>>()
    })?;
    Ok(parts.into_iter().flatten().collect())
}
