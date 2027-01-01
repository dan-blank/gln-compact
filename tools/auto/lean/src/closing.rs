//! `drop` from a list on a part of the repository: who outside that part names what would go. A declaration that text names which
//! stays is held, and with it all that it names (`hold`); or the unused ones that name it join (`auto close`, `joined`).
use crate::{direct::Held, listed::{Row, exported_lines, rows, unnamed}, merge::code_lines, outside::{Names, Outside, Second, Whole, heading, in_parts, names}, blocks::{Keep, second_names}, text::{blank, prefixes, words}, tree::{Direct, Tree}, waiting};
use auto_general::{Res, edit::Edit};
use std::{cell::OnceCell, collections::{BTreeMap, BTreeSet, HashMap, HashSet}, fs};

/// What names a declaration.
pub enum By {
    /// Another one of the list.
    One(usize),
    /// Other text of this file.
    Text(usize),
    /// A command of this file that loses the word when the declaration goes (`p2m_export`, `p2m_alias`).
    Command(usize),
}

pub struct Unused {
    pub edit: Edit,
    pub file: usize,
    /// First and last line, from 1.
    lines: (usize, usize),
    /// It has an attribute (`@[simp]`, ...), so it can be in use without being named.
    pub marked: bool,
    /// Seen in its own file only. The list gives the name without saying so.
    private: bool,
    by: OnceCell<Vec<By>>,
}

pub struct Closing {
    pub whole: Whole,
    pub all: Vec<Unused>,
    /// Not at the place the list says.
    pub old: Vec<Held>,
    outside: Outside,
    /// The plan is whole (`needs` in config.json).
    whole_plan: bool,
    /// File in `outside` -> file in `whole`; its declarations of the list; its lines with commands.
    read: Vec<(usize, Vec<usize>, BTreeSet<usize>)>,
    seen_from: HashMap<usize, OnceCell<BTreeSet<usize>>>,
}

/// `only` in config.json: a line is a folder, a file, or a file and the name of one declaration in it.
#[derive(Default)]
pub struct Only {
    below: Vec<String>,
    pub one: HashSet<(String, String)>,
}

impl Only {
    pub fn read(d: &Direct) -> Res<Only> {
        let mut out = Only::default();
        let Some(path) = &d.only else { return Ok(Only { below: vec![String::new()], ..out }) };
        for l in fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?.lines().filter(|l| !l.trim().is_empty()) {
            match l.split('\t').collect::<Vec<_>>()[..] {
                [file, name, ..] => _ = out.one.insert((file.into(), name.into())),
                _ => out.below.push(l.trim_end_matches('/').into()),
            }
        }
        Ok(out)
    }

    /// One without a name (`line N`) only if it is asked for by itself.
    pub fn has(&self, file: &str, name: &str) -> bool {
        !unnamed(name) && self.below.iter().any(|b| file.strip_prefix(b.as_str()).is_some_and(|r| b.is_empty() || r.is_empty() || r.starts_with('/'))) || self.one.contains(&(file.into(), name.into()))
    }
}

/// The rows of the list that are wanted, by file.
pub type Listed<'a> = HashMap<usize, Vec<Row<'a>>>;

pub fn by_file<'a>(whole: &Whole, table: &'a str, path: &str, wants: impl Fn(&Row) -> bool) -> Res<Listed<'a>> {
    let mut of = Listed::new();
    for r in rows(table, path)? {
        if let Some(&f) = whole.index.get(r.file).filter(|_| wants(&r)) {
            of.entry(f).or_default().push(r);
        }
    }
    Ok(of)
}

impl Closing {
    /// `wants`: does the run ask for this one. `text`: of a file that the tree of the run has.
    pub fn read(d: &Direct, list: &str, wants: impl Fn(&Row) -> bool, text: impl Fn(&str) -> Option<String> + Sync) -> Res<Closing> {
        let (whole, table) = (Whole::read(d)?, fs::read_to_string(list).map_err(|e| format!("{list}: {e}"))?);
        let of = by_file(&whole, &table, list, |r| d.statuses.iter().any(|s| s == r.status))?;
        Closing::of(d, whole, &of, wants, text)
    }

    pub fn of(d: &Direct, whole: Whole, of: &Listed, wants: impl Fn(&Row) -> bool, text: impl Fn(&str) -> Option<String> + Sync) -> Res<Closing> {
        let from: Vec<usize> = of.iter().filter(|(_, r)| r.iter().any(&wants)).map(|x| *x.0).collect();
        let above: Vec<usize> = whole.above(from.into_iter()).into_iter().collect();
        let end = |n: &str| n.rsplit('.').next().unwrap_or(n).to_string();
        let texts = |f: usize| text(&whole.files[f]).map_or_else(|| whole.text(&whole.files[f]), Ok);
        let given = in_parts(&above, |&f| {
            let mut second = Second::new();
            second_names(&texts(f)?, &mut second);
            Ok(second)
        })?;
        let mut second = Second::new();
        given.into_iter().flatten().for_each(|(old, new)| second.entry(old).or_default().extend(new));
        let ours: BTreeSet<String> = above.iter().filter_map(|f| of.get(f)).flatten().filter(|r| !unnamed(&r.name)).flat_map(|r| r.name.split(' ')).chain(second.values().flatten().map(String::as_str))
            .flat_map(|n| prefixes(n).take(2)).map(end).collect(); // the second is the type `T` of an `h.foo`
        let ours: HashSet<&str> = ours.iter().map(String::as_str).collect();
        type Read = (Vec<(Edit, (usize, usize), bool, bool)>, Vec<Held>, BTreeSet<usize>, Names);
        let parts: Vec<Read> = in_parts(&above, |f| {
            let (text, mut edits, mut old) = (texts(*f)?, vec![], vec![]);
            let line = |at: usize| text[..at].matches('\n').count() + 1;
            for r in of.get(f).into_iter().flatten() {
                match r.edit(&text) {
                    Ok(e) => {
                        let lines = (line(e.start), line(e.end.saturating_sub(1).max(e.start)));
                        let marked = text[e.start..e.end].contains("@[");
                        let own = blank(&text[e.start..e.end]);
                        let private = heading(&own).is_some_and(|(k, _)| words(&own).take_while(|w| w.1 != k).any(|w| w.1 == "private"));
                        edits.push((e, lines, marked, private));
                    }
                    Err(h) => old.push(h),
                }
            }
            Ok((edits, old, exported_lines(&text), names(&text, &ours, &HashSet::new())))
        })?;
        let (mut all, mut old, mut found, mut read) = (vec![], vec![], vec![], vec![]);
        for (&file, (edits, h, commands, n)) in above.iter().zip(parts) {
            read.push((file, (all.len()..all.len() + edits.len()).collect::<Vec<_>>(), commands));
            all.extend(edits.into_iter().map(|(edit, lines, marked, private)| Unused { edit, file, lines, marked, private, by: OnceCell::new() }));
            old.extend(h);
            found.push(n);
        }
        let seen_from = read.iter().filter(|r| !r.1.is_empty()).map(|r| (r.0, OnceCell::new())).collect();
        Ok(Closing { outside: Outside::of(d, found, second)?, whole_plan: d.needs.is_some(), whole, all, old, read, seen_from })
    }

    /// Can this file mean it: it stands there, or it is not private and the file imports it.
    pub fn seen(&self, i: usize, file: &str) -> bool {
        let me = &self.all[i];
        self.whole.index.get(file).is_some_and(|f| *f == me.file || !me.private && self.above(me.file).contains(f))
    }

    fn above(&self, file: usize) -> &BTreeSet<usize> {
        self.seen_from[&file].get_or_init(|| self.whole.above([file].into_iter()))
    }

    pub fn by(&self, i: usize) -> &[By] {
        let me = &self.all[i];
        me.by.get_or_init(|| {
            let above = self.above(me.file);
            let mut out = BTreeMap::<(u8, usize), By>::new();
            for (k, lines) in me.edit.names.iter().flat_map(|n| self.outside.places(n)) {
                let (file, mine, commands) = &self.read[k];
                for l in lines.iter().filter(|_| if me.private { *file == me.file } else { above.contains(file) }) {
                    let one = mine.iter().find(|j| self.all[**j].lines.0 <= *l && *l <= self.all[**j].lines.1);
                    match one {
                        Some(&j) if j == i => {}
                        Some(&j) => _ = out.insert((0, j), By::One(j)),
                        None if commands.contains(l) => _ = out.insert((1, *file), By::Command(*file)),
                        None => _ = out.insert((2, *file), By::Text(*file)),
                    }
                }
            }
            out.into_values().collect()
        })
    }

    /// Those of `on` that text names which stays, and why. `inside`: is this file compiled in the run; then its text has its say there.
    pub fn hold(&self, on: &BTreeSet<usize>, inside: impl Fn(usize) -> bool) -> BTreeMap<usize, String> {
        let mut held = BTreeMap::new();
        if self.whole_plan {
            return held;
        }
        for &i in on {
            let why = self.by(i).iter().find_map(|b| match b {
                By::One(j) if !on.contains(j) => Some(self.all[*j].file),
                By::Text(f) | By::Command(f) if !inside(*f) => Some(*f),
                _ => None,
            });
            if let Some(f) = why {
                held.insert(i, if inside(f) { format!("named by one that stays | {}", self.whole.files[f]) } else { format!("{} | {}", Keep::Outside, self.whole.files[f]) });
            }
        }
        let mut names = HashMap::<usize, Vec<usize>>::new();
        on.iter().for_each(|&i| self.by(i).iter().for_each(|b| if let By::One(j) = b { names.entry(*j).or_default().push(i) }));
        let mut todo: Vec<usize> = held.keys().copied().collect();
        while let Some(j) = todo.pop() {
            for &i in names.get(&j).into_iter().flatten() {
                if let std::collections::btree_map::Entry::Vacant(e) = held.entry(i) {
                    e.insert(format!("named by one that is held | {} in {}", self.all[j].edit.id, self.all[j].edit.file));
                    todo.push(i);
                }
            }
        }
        held
    }

    /// Those files of a tree that cannot be compiled there: not all that they import is in it. They are there for their import lines.
    pub fn light(&self, tree: &HashSet<&str>) -> BTreeSet<usize> {
        let there: BTreeSet<usize> = tree.iter().filter_map(|f| self.whole.index.get(*f)).copied().collect();
        let lack = there.iter().copied().filter(|&f| self.whole.imports[f].iter().any(|i| !there.contains(i)));
        let lack = self.whole.above(lack);
        there.intersection(&lack).copied().collect()
    }

    pub fn file(&self, f: usize) -> &str {
        &self.whole.files[f]
    }

    /// A file that is not in the tree imports it.
    pub fn imported_outside(&self, file: &str, tree: &HashSet<&str>) -> Option<&str> {
        self.whole.users[*self.whole.index.get(file)?].iter().map(|&u| self.whole.files[u].as_str()).find(|u| !tree.contains(u))
    }

    /// The files of a run that deletes these: to compile are the edited ones, what imports those directly (of `base`), and everything they import. A file
    /// that has only joined ones, none with an attribute, can matter to those that import it by its names alone, and `by` has looked at these: they are
    /// the second set, not compiled, there for their import lines.
    pub fn tree(&self, base: &BTreeSet<usize>, on: &BTreeSet<usize>) -> (BTreeSet<usize>, BTreeSet<usize>) {
        let commands = on.iter().flat_map(|&i| self.by(i)).filter_map(|b| if let By::Command(f) = b { Some(*f) } else { None });
        let edited: BTreeSet<usize> = on.iter().map(|&i| self.all[i].file).chain(commands).collect();
        let near: BTreeSet<usize> = on.iter().filter(|&i| base.contains(i) || self.all[*i].marked).map(|&i| self.all[i].file).collect();
        let users = |f: &usize| self.whole.users[*f].iter().copied();
        let compiled = self.whole.below(near.iter().flat_map(users).chain(edited.iter().copied()));
        let light = edited.iter().flat_map(users).filter(|u| !compiled.contains(u)).collect();
        (compiled, light)
    }

    /// With `join` everything of the list that names one that goes, goes too.
    fn close(&self, base: &BTreeSet<usize>, near: &BTreeSet<usize>, join: bool) -> (BTreeSet<usize>, BTreeMap<usize, String>, BTreeSet<usize>, BTreeSet<usize>) {
        let mut held = BTreeMap::<usize, String>::new();
        loop {
            let mut on: BTreeSet<usize> = base.iter().copied().filter(|i| !held.contains_key(i)).collect();
            let mut todo: Vec<usize> = if join { on.iter().copied().collect() } else { vec![] };
            while let Some(i) = todo.pop() {
                todo.extend(self.by(i).iter().filter_map(|b| if let By::One(j) = b { Some(*j) } else { None }).filter(|j| !held.contains_key(j) && on.insert(*j)));
            }
            let (tree, light) = self.tree(near, &on);
            let new = self.hold(&on, |f| tree.contains(&f));
            if new.is_empty() {
                return (on, held, tree, light);
            }
            held.extend(new);
        }
    }
}

/// `auto close STATE`: for the declarations that `only` asks for, both ways to keep the rest of the repository whole. Writes for each of
/// `hold` and `join` STATE/WAY.only.tsv (what goes: file, name, `joined` if it was not asked for), STATE/WAY.held.tsv and STATE/WAY.tree.txt (the
/// files of the run), and says what it costs. What waits for one of these files goes with it (waiting.rs). Nothing of the tree is read.
pub fn close(tree: &Tree) -> Res {
    let d = tree.config.direct.as_ref().ok_or("config.json has no `direct`")?;
    let (only, list) = (Only::read(d)?, d.list.as_ref().ok_or("config.json has no `list`")?);
    let (whole, table) = (Whole::read(d)?, fs::read_to_string(list).map_err(|e| format!("{list}: {e}"))?);
    let of = by_file(&whole, &table, list, |r| d.statuses.iter().any(|s| s == r.status))?;
    let waiting = d.waiting.as_ref().map_or(Ok(vec![]), |w| waiting::read(w))?;
    let led = waiting::led(&whole, &of, &waiting)?;
    let c = Closing::of(d, whole, &of, |r| only.has(r.file, &r.name) || led.contains(&(r.file.into(), r.name.to_string())), |_| None)?;
    let base: BTreeSet<usize> = (0..c.all.len()).filter(|&i| only.has(&c.all[i].edit.file, &c.all[i].edit.id)).collect();
    let waits = waiting::Waits::of(&c, &waiting, &led);
    let near: BTreeSet<usize> = base.iter().copied().filter(|i| !waits.at.contains_key(i)).collect();
    let (whole, mut said) = (&c.whole, vec![]);
    let file = |f: usize| whole.files[f].as_str();
    println!("way\tdeclarations\tlines\theld\tjoined\tlines of these\tin files\tfiles to compile\tcode lines of these\tonly import lines");
    for (way, join) in [("hold", false), ("join", true)] {
        let (mut on, mut held, mut files, mut light) = c.close(&base, &near, join);
        if !waiting.is_empty() {
            let (more, rides, line) = waits.ride(&on, &held, &near, &files);
            on = more;
            held.retain(|i, _| !on.contains(i));
            (files, light) = c.tree(&near, &on);
            files.extend(waits.texts(&on));
            light.retain(|f| !files.contains(f));
            auto_general::store::text(format!("{}/{way}.rides.tsv", tree.state), rides)?;
            said.push(format!("{way}: {line}"));
        }
        let row = |i: &usize| format!("{}\t{}", c.all[*i].edit.file, c.all[*i].edit.id);
        let new: Vec<usize> = on.difference(&base).copied().collect();
        let write = |end: &str, text: String| auto_general::store::text(format!("{}/{way}.{end}", tree.state), text);
        write("only.tsv", on.iter().map(|i| format!("{}{}\n", row(i), if base.contains(i) { "" } else { "\tjoined" })).collect())?;
        write("held.tsv", held.iter().map(|(i, why)| format!("{}\t{why}\n", row(i))).collect())?;
        write("tree.txt", files.union(&light).map(|&f| format!("{}\n", file(f))).collect())?;
        let lines = |x: &mut dyn Iterator<Item = &usize>| x.map(|&i| c.all[i].edit.lines).sum::<usize>();
        let code: usize = in_parts(&files.iter().copied().collect::<Vec<_>>(), |&f| Ok(code_lines(&blank(&whole.text(file(f))?))))?.into_iter().sum();
        println!("{way}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{code}\t{}", on.len(), lines(&mut on.iter()), base.iter().filter(|i| held.contains_key(i)).count(), new.len(), lines(&mut new.iter()),
            new.iter().map(|&i| c.all[i].file).collect::<BTreeSet<_>>().len(), files.len(), light.len());
    }
    said.iter().for_each(|l| println!("{l}"));
    Ok(())
}
