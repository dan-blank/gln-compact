//! Changes that wait: right in themselves, held only because some file would have to be compiled for them. One tracked text file
//! (`waiting` in config.json) for all runs. `auto wait` puts in what a run held (`land_drop.sh`), `auto close`, `plan` and `run` take out what has all its
//! files in the tree, `auto worth` says when the rest is worth a run. Places are names; an entry whose declaration is gone, or in use, is
//! passed over at every reading and leaves the file at the next `auto wait`.
//!
//! The list of unused declarations is made anew after each block, so of `drop` only the first link of a chain is here: what else goes with it is
//! read from that list each time.
use crate::{blocks::Keep, closing::{By, Closing, Listed, by_file}, outside::{Whole, heading}, text::*, tree::Tree};
use auto_general::{Res, say};
use std::{collections::{BTreeMap, BTreeSet, HashMap, HashSet}, fs};

/// Lines saved for each further file that is compiled: from here on it is worth it. The runs planned on 30 Dec 2026 save 18 or more, the one
/// refused (the rest of ZilberPink) about 1.
const WORTH: f64 = 5.0;
/// A run takes at most this part of its own size on top.
const FEW: usize = 10;
const KINDS: [&str; 5] = ["drop", "dedup", "cover", "assume", "weaken"];
const HEAD: &str = "kind\tfile\tdeclaration\tnamed in\tfiles to compile\tlines saved\trun";

#[derive(Clone)]
pub struct Entry {
    kind: String,
    file: String,
    /// As in the record of the run: for `assume` with the argument behind it.
    name: String,
    /// The first three files that name it, then how many more (`+4`).
    named: Vec<String>,
    /// All that a run with this alone would compile.
    files: usize,
    /// Lines of text that go, with what goes along; 0 for `assume` and `weaken`.
    lines: usize,
    run: String,
}

impl Entry {
    fn key(&self) -> (&str, &str, &str) {
        (&self.kind, &self.file, &self.name)
    }

    /// Is it this declaration: one name of a row of the list, or of a unit, is one of its names.
    fn is(&self, file: &str, name: &str) -> bool {
        let words = self.name.split(' ').take(if self.argument() { 1 } else { usize::MAX });
        self.file == file && words.into_iter().any(|w| name.split(' ').any(|n| n == w))
    }

    fn argument(&self) -> bool {
        matches!(self.kind.as_str(), "assume" | "weaken")
    }

    fn naming(&self) -> impl Iterator<Item = &String> {
        self.named.iter().filter(|n| !n.starts_with(['+', '-']))
    }
}

pub fn read(path: &str) -> Res<Vec<Entry>> {
    let text = if fs::exists(path)? { fs::read_to_string(path)? } else { String::new() };
    let one = |l: &str| match l.split('\t').collect::<Vec<_>>()[..] {
        [kind, file, name, named, files, lines, run] if KINDS.contains(&kind) => Some(Entry { kind: kind.into(), file: file.into(), name: name.into(), named: named.split(' ').map(String::from).collect(), files: files.parse().ok()?, lines: lines.parse().ok()?, run: run.into() }),
        _ => None,
    };
    text.lines().filter(|l| *l != HEAD && !l.is_empty()).map(|l| one(l).ok_or_else(|| format!("{path}: {l}").into())).collect()
}

fn write(path: &str, all: &mut [Entry]) -> Res {
    all.sort_by(|a, b| a.key().cmp(&b.key()));
    let rows: String = all.iter().map(|e| format!("{}\t{}\t{}\t{}\t{}\t{}\t{}\n", e.kind, e.file, e.name, e.named.join(" "), e.files, e.lines, e.run)).collect();
    auto_general::store::text(path, format!("{HEAD}\n{rows}"))
}

/// What the deletions among these could free: declarations of the list whose name stands in the text of one that goes, and so on. Too many
/// rather than too few; `Waits::go` looks closer. With the entries themselves.
pub fn led(whole: &Whole, of: &Listed, waiting: &[Entry]) -> Res<HashSet<(String, String)>> {
    let mut ends = HashMap::<&str, Vec<(usize, usize)>>::new();
    for (&f, rows) in of {
        rows.iter().enumerate().for_each(|(k, r)| r.name.split(' ').for_each(|n| ends.entry(n.rsplit('.').next().unwrap_or(n)).or_default().push((f, k))));
    }
    let mut todo: Vec<(usize, usize)> = vec![];
    for e in waiting.iter().filter(|e| e.kind == "drop") {
        let Some(&f) = whole.index.get(&e.file) else { continue };
        todo.extend(of.get(&f).into_iter().flatten().enumerate().filter(|(_, r)| e.is(r.file, &r.name)).map(|(k, _)| (f, k)));
    }
    let (mut seen, mut below, mut texts) = (todo.iter().copied().collect::<HashSet<_>>(), HashMap::<usize, BTreeSet<usize>>::new(), HashMap::<usize, String>::new());
    while let Some((f, k)) = todo.pop() {
        let r = &of[&f][k];
        let text = match texts.entry(f) {
            std::collections::hash_map::Entry::Occupied(e) => e.into_mut(),
            std::collections::hash_map::Entry::Vacant(e) => e.insert(blank(&whole.text(&whole.files[f])?)),
        };
        let own: String = text.lines().skip(r.first.saturating_sub(1)).take(r.last + 1 - r.first.min(r.last)).flat_map(|l| [l, "\n"]).collect();
        let sees = below.entry(f).or_insert_with(|| whole.below([f].into_iter()));
        for x in tokens(&own).flat_map(|t| t.split('.')).filter_map(|p| ends.get(p)).flatten() {
            if sees.contains(&x.0) && seen.insert(*x) {
                todo.push(*x);
            }
        }
    }
    Ok(seen.into_iter().map(|(f, k)| (whole.files[f].clone(), of[&f][k].name.to_string())).collect())
}

/// An entry as it stands today.
struct Want {
    entry: usize,
    goes: BTreeSet<usize>,
    needs: BTreeSet<usize>,
}

/// Entries that share their files.
struct Group {
    of: Vec<usize>,
    lines: usize,
    needs: BTreeSet<usize>,
}

fn rate(lines: usize, files: usize) -> f64 {
    lines as f64 / files.max(1) as f64
}

/// Each group begins with the best one, lines for files, and takes the next as long as it gets no worse by it.
fn groups(wants: &[Want], lines: impl Fn(usize) -> usize) -> Vec<Group> {
    let mut left: Vec<usize> = (0..wants.len()).collect();
    let mut out = vec![];
    while !left.is_empty() {
        let (mut g, mut goes) = (Group { of: vec![], lines: 0, needs: BTreeSet::new() }, BTreeSet::new());
        loop {
            let more = |i: usize| (wants[i].goes.difference(&goes).map(|&u| lines(u)).sum::<usize>(), wants[i].needs.difference(&g.needs).count());
            let best = left.iter().map(|&i| (i, more(i))).map(|(i, (l, f))| (i, l, if f == 0 { f64::INFINITY } else { rate(l, f) })).max_by(|a, b| a.2.total_cmp(&b.2).then(b.0.cmp(&a.0)));
            let Some((i, l, _)) = best.filter(|b| g.of.is_empty() || b.2 >= rate(g.lines, g.needs.len())) else { break };
            left.retain(|k| *k != i);
            g.of.push(i);
            g.lines += l;
            goes.extend(&wants[i].goes);
            g.needs.extend(&wants[i].needs);
        }
        out.push(g);
    }
    out
}

pub struct Waits<'a> {
    c: &'a Closing,
    all: &'a [Entry],
    /// Unit of `c` -> entry.
    pub at: BTreeMap<usize, usize>,
    led: BTreeSet<usize>,
}

impl<'a> Waits<'a> {
    pub fn of(c: &'a Closing, all: &'a [Entry], led: &HashSet<(String, String)>) -> Waits<'a> {
        let key = |i: usize| (c.all[i].edit.file.clone(), c.all[i].edit.id.clone());
        let led: BTreeSet<usize> = (0..c.all.len()).filter(|&i| !led.is_empty() && led.contains(&key(i))).collect();
        let mut of = HashMap::<&str, Vec<usize>>::new();
        all.iter().enumerate().filter(|(_, e)| e.kind == "drop").for_each(|(k, e)| of.entry(&e.file).or_default().push(k));
        let entry = |i: usize| of.get(c.all[i].edit.file.as_str())?.iter().copied().find(|&k| all[k].is(&c.all[i].edit.file, &c.all[i].edit.id));
        let at = led.iter().filter_map(|&i| Some((i, entry(i)?))).collect();
        Waits { c, all, at, led }
    }

    /// `on` and `new`, all of the list that names one of `new`, and what then nothing names any more.
    fn go(&self, on: &BTreeSet<usize>, new: impl Iterator<Item = usize>, held: &BTreeSet<usize>) -> BTreeSet<usize> {
        let mut on = on.clone();
        let mut todo: Vec<usize> = new.collect();
        on.extend(&todo);
        while let Some(i) = todo.pop() {
            todo.extend(self.c.by(i).iter().filter_map(|b| if let By::One(j) = b { Some(*j) } else { None }).filter(|j| on.insert(*j)));
        }
        loop {
            let free = |i: &usize| !on.contains(i) && !self.c.by(*i).is_empty() && self.c.by(*i).iter().all(|b| matches!(b, By::One(j) if on.contains(j)));
            let more: Vec<usize> = self.led.union(held).copied().filter(free).collect();
            if more.is_empty() {
                return on;
            }
            on.extend(more);
        }
    }

    /// The files whose other text names one of these, with what they import: the compiler has to say what it means there.
    pub fn texts(&self, on: &BTreeSet<usize>) -> BTreeSet<usize> {
        self.c.whole.below(on.iter().flat_map(|&i| self.c.by(i)).filter_map(|b| if let By::Text(f) | By::Command(f) = b { Some(*f) } else { None }))
    }

    /// `near`: those whose importers are compiled (closing.rs, `tree`).
    fn needs(&self, near: &BTreeSet<usize>, goes: &BTreeSet<usize>) -> BTreeSet<usize> {
        &self.c.tree(near, goes).0 | &self.texts(goes)
    }

    fn lines(&self, goes: impl Iterator<Item = usize>) -> usize {
        goes.map(|i| self.c.all[i].edit.lines).sum()
    }

    /// For each entry `go` from `on`. What is free with `on` alone is found once; after that only those are looked at which one that goes names.
    fn wants(&self, on: &BTreeSet<usize>, held: &BTreeSet<usize>) -> Vec<Want> {
        let ones = |i: usize| self.c.by(i).iter().filter_map(|b| if let By::One(j) = b { Some(*j) } else { None });
        let mut named = HashMap::<usize, Vec<usize>>::new();
        self.led.union(held).for_each(|&i| ones(i).for_each(|j| named.entry(j).or_default().push(i)));
        let base = self.go(on, [].into_iter(), held);
        let from = |i: usize| {
            let mut new = BTreeSet::new();
            let mut todo = vec![i];
            while let Some(i) = todo.pop() {
                if base.contains(&i) || !new.insert(i) {
                    continue;
                }
                todo.extend(ones(i));
                let goes = |j: &usize| base.contains(j) || new.contains(j);
                todo.extend(named.get(&i).into_iter().flatten().filter(|k| self.c.by(**k).iter().all(|b| matches!(b, By::One(j) if goes(j)))));
            }
            new.extend(base.difference(on));
            new
        };
        // many share their files
        let mut known = HashMap::<[BTreeSet<usize>; 2], BTreeSet<usize>>::new();
        self.at.iter().filter(|x| !on.contains(x.0)).map(|(&i, &entry)| {
            let goes = from(i);
            let mut asks: BTreeSet<usize> = goes.iter().map(|&i| self.c.all[i].file).collect();
            goes.iter().flat_map(|&i| self.c.by(i)).for_each(|b| if let By::Text(f) | By::Command(f) = b { asks.insert(*f); });
            let marked = goes.iter().filter(|&&i| self.c.all[i].marked).map(|&i| self.c.all[i].file).collect();
            let needs = known.entry([asks, marked]).or_insert_with(|| self.needs(&BTreeSet::new(), &goes)).clone();
            Want { entry, needs, goes }
        }).collect()
    }

    /// For a run that deletes `on` and compiles `files`: what goes now; a table of all that waits (for WAY.rides.tsv); a line about it.
    pub fn ride(&self, on: &BTreeSet<usize>, held: &BTreeMap<usize, String>, near: &BTreeSet<usize>, files: &BTreeSet<usize>) -> (BTreeSet<usize>, String, String) {
        let held: BTreeSet<usize> = held.keys().copied().collect();
        // some of them can be what the run was made for
        let own: BTreeSet<usize> = on.iter().copied().filter(|i| self.at.contains_key(i)).collect();
        let was = on;
        // what only the run itself held goes without a further file
        let on = self.go(on, own.iter().copied(), &held);
        let mut have = files | &self.needs(near, &on);
        let few = have.len() / FEW;
        let mut wants = self.wants(&on, &held);
        let all: Vec<(usize, usize, usize)> = wants.iter().map(|w| (w.entry, self.lines(w.goes.iter().copied()), w.needs.difference(&have).count())).collect();
        wants.iter_mut().for_each(|w| w.needs = &w.needs - &have);
        let (mut take, mut further) = (BTreeSet::new(), 0);
        for g in groups(&wants, |i| self.c.all[i].edit.lines) {
            let more: BTreeSet<usize> = &g.needs - &have;
            if more.is_empty() || further + more.len() <= few && rate(g.lines, more.len()) >= WORTH {
                further += more.len();
                have.extend(more);
                take.extend(g.of.iter().map(|&k| wants[k].entry));
            }
        }
        let new = self.go(&on, self.at.iter().filter(|x| take.contains(x.1)).map(|x| *x.0), &held);
        let mut table = "kind\tfile\tdeclaration\tlines saved\tfurther files\trides along\n".to_string();
        let row = |e: &Entry, lines, more, how: &str| format!("{}\t{}\t{}\t{lines}\t{more}\t{how}\n", e.kind, e.file, e.name);
        all.iter().for_each(|&(e, lines, more)| table += &row(&self.all[e], lines, more, if take.contains(&e) { "yes" } else { "no" }));
        self.at.iter().filter(|x| on.contains(x.0) && !was.contains(x.0)).for_each(|(&i, &e)| table += &row(&self.all[e], self.c.all[i].edit.lines, 0, "yes"));
        let mut later = BTreeMap::<&str, usize>::new();
        for e in self.all.iter().filter(|e| e.kind != "drop") {
            let more = self.missing(e, &have);
            if more == Some(0) {
                *later.entry(&e.kind).or_default() += 1;
            }
            more.into_iter().for_each(|m| table += &row(e, e.lines, m, "own run"));
        }
        let least = all.iter().filter(|x| !take.contains(&x.0)).map(|x| x.2).min();
        let mut line = format!("{} waiting changes ride along ({} lines, {} declarations, {further} further files)", self.at.keys().filter(|i| new.contains(i) && !was.contains(i)).count(), self.lines(new.difference(was).copied()), new.len() - was.len());
        least.into_iter().for_each(|l| line += &format!("; {} stay, the nearest needs {l} further files", self.at.keys().filter(|i| !new.contains(i)).count()));
        later.into_iter().for_each(|(k, n)| line += &format!("; {n} of `{k}` have all files in this tree: a run of that kind after it"));
        (new, table, line)
    }

    /// How many files a tree lacks for an entry; None: its file is gone.
    fn missing(&self, e: &Entry, have: &BTreeSet<usize>) -> Option<usize> {
        missing(&self.c.whole, e).map(|n| n.difference(have).count())
    }
}

fn missing(whole: &Whole, e: &Entry) -> Option<BTreeSet<usize>> {
    let own = *whole.index.get(&e.file)?;
    Some(whole.below(e.naming().filter_map(|f| whole.index.get(f)).copied().chain([own])))
}

/// Before a run of another kind than `drop`: which of its kind have all their files in the tree. Their files count as part of the block; the
/// run finds the change again by itself, and holds it again if yet another file names it.
pub fn rides(tree: &mut Tree, kind: &str) -> Res {
    let Some(d) = tree.config.direct.as_ref().filter(|d| d.waiting.is_some() && kind != "drop") else { return Ok(()) };
    let all: Vec<Entry> = read(d.waiting.as_deref().unwrap_or(""))?.into_iter().filter(|e| e.kind == kind).collect();
    if all.is_empty() {
        return Ok(());
    }
    let whole = Whole::read(d)?;
    let have: BTreeSet<usize> = tree.modules().values().filter_map(|f| whole.index.get(f)).copied().collect();
    let (mut also, mut n, mut table) = (BTreeSet::new(), 0, "kind\tfile\tdeclaration\tfurther files\n".to_string());
    for e in &all {
        let Some(more) = missing(&whole, e).map(|m| m.difference(&have).count()) else { continue };
        table += &format!("{kind}\t{}\t{}\t{more}\n", e.file, e.name);
        if more == 0 {
            also.insert(e.file.clone());
            n += 1;
        }
    }
    auto_general::store::text(format!("{}/{kind}.rides.tsv", tree.state), table)?;
    say(format!("{n} waiting changes ride along, in {} files; {} stay ({kind}.rides.tsv says how many files each lacks)", also.len(), all.len() - n));
    if let Some(d) = tree.config.direct.as_mut() {
        d.also = also;
    }
    Ok(())
}

/// What the run in this state held for the price only, and what it deleted.
fn held(tree: &Tree, only: Option<&str>, run: &str) -> Res<(Vec<Entry>, HashSet<(String, String, String)>)> {
    let price = |why: &str| why.starts_with(&Keep::Outside.to_string()) || why.starts_with("named by one that stays");
    let entry = |kind: &str, file: &str, name: &str, why: &str| Entry { kind: kind.into(), file: file.into(), name: name.into(), named: vec![why.split_once(" | ").filter(|_| kind == "drop").map_or("-", |x| x.1).into()], files: 0, lines: 0, run: run.into() };
    let (mut out, mut done) = (vec![], HashSet::new());
    if let Some(way) = only.and_then(|o| o.strip_suffix(".only.tsv")) {
        for l in fs::read_to_string(format!("{way}.held.tsv")).unwrap_or_default().lines() {
            if let [file, name, why] = l.split('\t').collect::<Vec<_>>()[..] && price(why) {
                out.push(entry("drop", file, name, why));
            }
        }
    }
    for kind in KINDS {
        for l in fs::read_to_string(format!("{}/record/{kind}.tsv", tree.state)).unwrap_or_default().lines().skip(1) {
            match l.split('\t').collect::<Vec<_>>()[..] {
                [file, _, _, name, _, "held", why] if price(why) => out.push(entry(kind, file, name, why)),
                [file, _, _, name, _, "applied", _] => _ = done.insert((kind.into(), file.into(), name.into())),
                _ => {}
            }
        }
    }
    Ok((out, done))
}

/// The entries as they are today, with their price; those that are not true any more go.
struct Today {
    /// For each kind of its own what is worth asking: `drop` first.
    parts: Vec<(Closing, Vec<Want>)>,
    all: Vec<Entry>,
    gone: usize,
}

fn today(tree: &Tree, list: &str, all: Vec<Entry>, done: &HashSet<(String, String, String)>) -> Res<Today> {
    let d = tree.config.direct.as_ref().ok_or("config.json has no `direct`")?;
    let table = fs::read_to_string(list).map_err(|e| format!("{list}: {e}"))?;
    let unused = |s: &str| if d.statuses.is_empty() { s == "unused" } else { d.statuses.iter().any(|x| x == s) };
    let (mut parts, mut stay, mut seen) = (vec![], vec![], BTreeSet::new());
    for drop in [true, false] {
        let mine: Vec<usize> = (0..all.len()).filter(|&k| (all[k].kind == "drop") == drop).collect();
        let own: Vec<Entry> = mine.iter().map(|&k| all[k].clone()).collect();
        if own.is_empty() {
            continue;
        }
        let whole = Whole::read(d)?;
        let files: HashSet<&str> = own.iter().map(|e| e.file.as_str()).collect();
        let named = |file: &str, name: &str| files.contains(file) && own.iter().any(|e| e.is(file, name));
        let of = by_file(&whole, &table, list, |r| if drop { unused(r.status) } else { named(r.file, &r.name) })?;
        let led = if drop { led(&whole, &of, &own)? } else { HashSet::new() };
        let gone = |file: &str, name: &str| drop && done.contains(&("drop".into(), file.into(), name.into()));
        let c = Closing::of(d, whole, &of, |r| !drop || led.contains(&(r.file.into(), r.name.to_string())) || gone(r.file, &r.name), |_| None)?;
        let mut wants = if drop {
            let w = Waits::of(&c, &own, &led);
            let on = (0..c.all.len()).filter(|&i| gone(&c.all[i].edit.file, &c.all[i].edit.id)).collect();
            w.wants(&on, &BTreeSet::new())
        } else {
            let one = |(k, e): (usize, &Entry)| {
                let i = (0..c.all.len()).find(|&i| e.is(&c.all[i].edit.file, &c.all[i].edit.id))?;
                let file = c.all[i].file;
                let names = c.by(i).iter().map(|b| match b { By::One(j) => c.all[*j].file, By::Text(f) | By::Command(f) => *f });
                let needs = c.whole.below(names.chain(c.whole.users[file].iter().copied()).chain([file]));
                Some(Want { entry: k, goes: [i].into(), needs })
            };
            own.iter().enumerate().filter_map(one).collect()
        };
        for w in &mut wants {
            let e = &mut stay_entry(&all[mine[w.entry]], &c, w);
            seen.insert(mine[w.entry]);
            w.entry = stay.len();
            stay.push(e.clone());
        }
        // the list can be older than the text: then nothing is known about it
        for k in mine.into_iter().filter(|k| !seen.contains(k)).collect::<Vec<_>>() {
            let e = &all[k];
            if c.old.iter().any(|h| e.is(&h.file, &h.name)) && declares(&c.whole.text(&e.file)?, e) {
                stay.push(e.clone());
            }
        }
        // with another one no dearer than itself it goes along: that one is enough
        let mut at = HashMap::<&str, Vec<usize>>::new();
        c.all.iter().enumerate().for_each(|(i, u)| at.entry(&u.edit.file).or_default().push(i));
        let units = |w: &Want| at.get(stay[w.entry].file.as_str()).into_iter().flatten().copied().filter(|&i| stay[w.entry].is(&c.all[i].edit.file, &c.all[i].edit.id)).collect();
        let own: Vec<Vec<usize>> = if drop { wants.iter().map(units).collect() } else { vec![] };
        let mut bring = HashMap::<usize, Vec<usize>>::new(); // unit -> the wants with which it goes
        wants.iter().enumerate().filter(|_| drop).for_each(|(b, y)| y.goes.iter().for_each(|i| bring.entry(*i).or_default().push(b)));
        let lead: Vec<usize> = (0..own.len()).filter(|&a| own[a].iter().filter_map(|i| bring.get(i)).flatten().any(|&b| {
            let (x, y) = (&wants[a], &wants[b]);
            a != b && y.needs.len() <= x.needs.len() && y.needs.is_subset(&x.needs) && !(b > a && own[b].iter().any(|i| x.goes.contains(i)) && x.needs == y.needs)
        })).collect();
        let lead: BTreeSet<usize> = lead.into_iter().map(|a| wants[a].entry).collect();
        wants.retain(|w| !lead.contains(&w.entry));
        lead.iter().for_each(|&k| stay[k].run.clear());
        parts.push((c, wants));
    }
    // out with those that another one brings
    let new: Vec<Option<usize>> = stay.iter().scan(0, |n, e| Some((!e.run.is_empty()).then(|| { *n += 1; *n - 1 }))).collect();
    parts.iter_mut().flat_map(|p| &mut p.1).for_each(|w| w.entry = new[w.entry].unwrap_or(0));
    let brought = new.iter().filter(|n| n.is_none()).count();
    stay.retain(|e| !e.run.is_empty());
    Ok(Today { gone: all.len() - stay.len() - brought, all: stay, parts })
}

fn stay_entry(e: &Entry, c: &Closing, w: &Want) -> Entry {
    let mut e = e.clone();
    let i = w.goes.iter().copied().find(|&i| e.is(&c.all[i].edit.file, &c.all[i].edit.id));
    let by = i.map_or(&[][..], |i| c.by(i)).iter().map(|b| match b { By::One(j) => c.all[*j].file, By::Text(f) | By::Command(f) => *f });
    let by: BTreeSet<&str> = by.map(|f| c.file(f)).filter(|f| *f != e.file).collect();
    e.named = by.iter().take(3).map(|f| f.to_string()).chain((by.len() > 3).then(|| format!("+{}", by.len() - 3))).collect();
    if e.named.is_empty() {
        e.named = vec!["-".into()];
    }
    e.files = w.needs.len();
    e.lines = if e.argument() { 0 } else { w.goes.iter().map(|&i| c.all[i].edit.lines).sum() };
    e
}

fn declares(text: &str, e: &Entry) -> bool {
    blank(text).lines().filter_map(heading).any(|(_, n)| !n.is_empty() && e.name.split(' ').any(|w| ends(w, n)))
}

/// `auto wait` and `auto worth`. STATE: of any run on a block of the repository.
pub fn command(wait: bool, state: &str, path: &str, list: &str, last: &str) -> Res {
    let tree = Tree::open(state)?;
    let old = read(path)?;
    if wait {
        let (new, done) = held(&tree, tree.config.direct.as_ref().and_then(|d| d.only.as_deref()), last)?;
        let (mut keys, mut all) = (BTreeSet::new(), vec![]);
        let was = old.len();
        let mut came = 0;
        for (e, fresh) in new.into_iter().map(|e| (e, true)).chain(old.into_iter().map(|e| (e, false))) {
            let key = (e.kind.clone(), e.file.clone(), e.name.clone());
            if !done.contains(&key) && keys.insert(key) {
                came += fresh as usize;
                all.push(e);
            }
        }
        let (asked, t) = (all.len(), today(&tree, list, all, &done)?);
        let mut all = t.all;
        write(path, &mut all)?;
        println!("{path}: {was} before, {came} held by {last} for the price only, {} now; {} not true any more, {} go along with another one", all.len(), t.gone, asked - all.len() - t.gone);
        return Ok(());
    }
    let t = today(&tree, list, old, &HashSet::new())?;
    fs::create_dir_all(last)?;
    println!("group\tkind\tentries\tlines saved\tfiles to compile\tlines for a file\tworth a run\tbegins with");
    let mut n = 0;
    for (c, wants) in &t.parts {
        for kind in KINDS {
            let wants: Vec<Want> = wants.iter().filter(|w| t.all[w.entry].kind == kind).map(|w| Want { entry: w.entry, goes: w.goes.clone(), needs: w.needs.clone() }).collect();
            for g in groups(&wants, |i| if matches!(kind, "assume" | "weaken") { 0 } else { c.all[i].edit.lines }) {
                n += 1;
                let of = || g.of.iter().map(|&k| &t.all[wants[k].entry]);
                auto_general::store::text(format!("{last}/{n}.txt"), of().map(|e| format!("{}\t{}\n", e.file, e.name)).collect::<String>())?;
                let r = rate(g.lines, g.needs.len());
                let first = of().next().map_or("", |e| &e.name);
                println!("{n}\t{kind}\t{}\t{}\t{}\t{r:.1}\t{}\t{first}", g.of.len(), g.lines, g.needs.len(), if r >= WORTH { "yes" } else { "no" });
            }
        }
    }
    println!("{} not true any more (they leave the file at the next landing); worth a run: {WORTH} lines for a file", t.gone);
    Ok(())
}
