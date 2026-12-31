//! Sets of files that can go because what others use of them has an equal elsewhere. The users cite the equal one; what has no equal but serves only
//! the set goes with it. So the price is that of the few users, not one merge per declaration. Reads the graph of the proofs and the source, compiles nothing.
use crate::Res;
use crate::compare::{Names, Place, Sees, code_lines, sources};
use crate::equal::Cited;
use crate::source::{Command, SourceFile, in_word};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fmt::Write as _;
use std::path::Path;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

const THREADS: usize = 6;
/// Code lines that must go for one processor hour more.
const WORTH: f64 = 1500.0;
pub const NONE: u32 = u32::MAX;

/// Every declaration of the source with a number of its own.
pub struct World {
    pub files: Vec<SourceFile>,
    pub sees: Sees,
    pub from: Vec<u32>,
    pub file: Vec<u32>,
    pub lines: Vec<u32>,
    pub used: Vec<bool>,
    pub frozen: Vec<bool>,
    pub needs: Vec<Vec<u32>>,
    pub class: Vec<u32>,
    pub hours: Vec<f64>,
    /// Hours for the file with all its imports.
    pub below: Vec<f64>,
    pub importers: Vec<Vec<u32>>,
    pub of: HashMap<String, u32>,
}

/// What earlier sets have changed.
pub struct State {
    pub gone: Vec<bool>,
    pub users: Vec<Vec<u32>>,
    pub needs: Vec<Vec<u32>>,
    pub members: HashMap<u32, Vec<u32>>,
}

#[derive(Default, Clone)]
pub struct Answer {
    pub set: Vec<u32>,
    /// Declaration, the one to cite instead, files of users that are written.
    pub cited: BTreeMap<u32, u32>,
    pub stays: BTreeSet<u32>,
    pub users: BTreeSet<u32>,
    pub untouched: BTreeSet<u32>,
    pub whole: BTreeSet<u32>,
    pub written: BTreeSet<u32>,
    pub tree: usize,
    pub hours: f64,
    /// Lines of used declarations that go, and of all others in the files.
    pub lines: u64,
    pub unused: u64,
    pub named: usize,
    pub with_equal: usize,
}

impl Answer {
    fn value(&self) -> f64 {
        self.lines as f64 - WORTH * self.hours
    }
}

/// How the name Lean gives to an instance fits the words of the instance: letters of the name that they explain.
fn fits(name: &str, code: &str) -> usize {
    let lower = name.to_lowercase();
    let words: BTreeSet<String> = code.split(|c| !in_word(c)).map(|w| w.rsplit('.').next().unwrap_or(w).to_lowercase()).filter(|w| w.len() > 2 && w != "instance").collect();
    words.iter().filter(|w| lower.contains(w.as_str())).map(|w| w.len()).sum()
}

impl World {
    pub fn read(repo: &str, revision: &str, numbers: &Path, graph: &Path, statuses: &Path) -> Res<World> {
        let mut files = sources(repo, revision)?;
        let mut frozen_names: HashSet<String> = files.iter().filter(|f| f.path == "Challenge.lean").flat_map(|f| f.items.iter().flat_map(|i| i.names.clone())).collect();
        files.retain(|f| f.path != "Challenge.lean");
        let sees = Sees::new(&files)?;
        let mut from = vec![0u32];
        files.iter().for_each(|f| from.push(from[from.len() - 1] + f.items.len() as u32));
        let total = from[files.len()] as usize;
        let id = |p: Place| from[p.0 as usize] + p.1;
        let mut names = Names { public: HashMap::new(), private: HashMap::new(), twins: HashMap::new() };
        let (mut file, mut lines) = (Vec::with_capacity(total), Vec::with_capacity(total));
        let mut nameless: HashMap<&str, Vec<Place>> = HashMap::new();
        for (f, s) in files.iter().enumerate() {
            for (i, item) in s.items.iter().enumerate() {
                file.push(f as u32);
                lines.push(code_lines(&s.code[item.start..item.end]) as u32);
                for name in &item.names {
                    if item.private { names.private.insert((&s.module, name), (f as u32, i as u32)) } else { names.public.insert(name, (f as u32, i as u32)) };
                }
                if item.names.is_empty() && item.command == Command::Instance {
                    nameless.entry(&item.space).or_default().push((f as u32, i as u32));
                }
            }
        }
        let status = std::fs::read_to_string(statuses)?;
        let mut used = vec![false; total];
        for r in status.lines().map(|l| l.split('\t').collect::<Vec<_>>()).filter(|r| r[6] == "used") {
            let module = r[1].trim_end_matches(".lean").replace('/', ".");
            r[5].split(' ').filter_map(|n| names.private.get(&(module.as_str(), n)).or_else(|| names.public.get(n))).for_each(|&p| used[id(p) as usize] = true);
        }
        let text = std::fs::read_to_string(numbers)?;
        let rows: Vec<(&str, &str, u32)> = text.lines().map(|l| l.split('\t').collect::<Vec<_>>()).map(|r| Ok::<_, std::num::ParseIntError>((r[1], r[2], r[3].parse()?))).collect::<Result<_, _>>()?;
        let mut owner: Vec<u32> = vec![NONE; rows.len()];
        let mut class = vec![NONE; total];
        for (c, r) in rows.iter().enumerate() {
            if let Some((p, exact)) = names.owner(r.1) {
                owner[c] = id(p);
                if exact && matches!(r.0, "theorem" | "def" | "inductive") && class[id(p) as usize] == NONE {
                    class[id(p) as usize] = r.2;
                }
            }
        }
        // instances whose name Lean made up: found by namespace, by what they cite, and by the words in their name; those of `deriving` belong to their type
        let graph = Cited::open(graph)?;
        let (mut taken, mut lost, mut found) = (HashSet::new(), 0, 0);
        let mut lost_needs = vec![];
        for c in 0..rows.len() {
            let (_, name, _) = rows[c];
            let (module, public) = name.strip_prefix("_private.").and_then(|r| r.split_once(".0.")).map_or((None, name), |r| (Some(r.0), r.1));
            if owner[c] != NONE { continue }
            let at = public.split('.').position(|p| p.starts_with("inst") && p.len() > 4);
            let cites: BTreeSet<u32> = graph.statement(c as u32).iter().chain(graph.value(c as u32)).map(|&x| owner[x as usize]).filter(|&d| d != NONE).collect();
            // one that cites nothing of this source is the library's
            if cites.is_empty() { continue }
            let Some(at) = at else {
                if !cites.is_empty() { lost += 1; if std::env::var("LOST").is_ok() { println!("LOST\t{name}\t{}", cites.iter().map(|&d| { let f = file[d as usize] as usize; format!("{}:{}", files[f].path, files[f].items[(d - from[f]) as usize].names.join(" ")) }).take(3).collect::<Vec<_>>().join("\t")); } lost_needs.extend(cites); }
                continue;
            };
            let parts: Vec<&str> = public.split('.').collect();
            let (space, last) = (parts[..at].join("."), parts[at]);
            let best = nameless.get(space.as_str()).into_iter().flatten().filter(|p| module.is_none_or(|m| m == files[p.0 as usize].module) && !taken.contains(&(**p, last)))
                .filter(|p| cites.iter().all(|&d| sees.has(p.0, file[d as usize])))
                .map(|&p| (fits(&last[4..], &files[p.0 as usize].code[files[p.0 as usize].items[p.1 as usize].start..files[p.0 as usize].items[p.1 as usize].end].split(":=").next().unwrap_or("")), std::cmp::Reverse(p))).max().filter(|b| b.0 >= 3);
            let place = match best {
                Some((_, std::cmp::Reverse(p))) => Some(id(p)),
                None => cites.iter().copied().filter(|&d| last.ends_with(crate::compare::last_part(files[file[d as usize] as usize].items[(d - from[file[d as usize] as usize]) as usize].names.first().map_or("?", |n| n)))).max(),
            };
            match place {
                Some(d) => { owner[c] = d; used[d as usize] = true; found += 1; if parts.len() == at + 1 { if class[d as usize] == NONE { class[d as usize] = rows[c].2; } if let Some((_, std::cmp::Reverse(p))) = best { taken.insert((p, last)); } } }
                None if cites.is_empty() => {}
                None => { lost += 1; if std::env::var("LOST").is_ok() { println!("LOST\t{name}\t{}", cites.iter().map(|&d| { let f = file[d as usize] as usize; format!("{}:{}", files[f].path, files[f].items[(d - from[f]) as usize].names.join(" ")) }).take(3).collect::<Vec<_>>().join("\t")); } lost_needs.extend(cites); }
            }
        }
        let mut needs = vec![vec![]; total];
        let mut frozen = vec![false; total];
        let mut frozen_needs: HashMap<u32, Vec<u32>> = HashMap::new();
        for c in 0..rows.len() {
            let d = owner[c];
            if d == NONE { continue }
            needs[d as usize].extend(graph.statement(c as u32).iter().chain(graph.value(c as u32)).map(|&x| owner[x as usize]).filter(|&x| x != NONE && x != d));
            let value: &[u32] = if rows[c].0 == "theorem" { &[] } else { graph.value(c as u32) };
            frozen_needs.entry(d).or_default().extend(graph.statement(c as u32).iter().chain(value).map(|&x| owner[x as usize]).filter(|&x| x != NONE && x != d));
        }
        needs.iter_mut().for_each(|v| { v.sort_unstable(); v.dedup(); });
        let mut todo: Vec<u32> = frozen_names.drain().filter_map(|n| names.public.get(n.as_str()).map(|&p| id(p))).collect();
        while let Some(d) = todo.pop() {
            if !std::mem::replace(&mut frozen[d as usize], true) { todo.extend(frozen_needs.get(&d).into_iter().flatten()); }
        }
        // what a constant without a place cites must stay
        lost_needs.iter().for_each(|&d| frozen[d as usize] = true);
        let hours: Vec<f64> = files.iter().map(|f| (3.0 + 0.028 * code_lines(&f.text) as f64) / 3600.0).collect();
        let of: HashMap<String, u32> = files.iter().enumerate().map(|(i, f)| (f.path.clone(), i as u32)).collect();
        let modules: HashMap<&str, u32> = files.iter().enumerate().map(|(i, f)| (f.module.as_str(), i as u32)).collect();
        let mut importers = vec![vec![]; files.len()];
        files.iter().enumerate().for_each(|(f, s)| s.imports.iter().filter_map(|m| modules.get(m.as_str())).for_each(|&g| importers[g as usize].push(f as u32)));
        eprintln!("files {}, declarations {total}, used {}, frozen {}, instances without a name placed {found}, constants without a place {lost}", files.len(), used.iter().filter(|u| **u).count(), frozen.iter().filter(|u| **u).count());
        drop((names, nameless, modules));
        let mut w = World { files, sees, from, file, lines, used, frozen, needs, class, hours, below: vec![], importers, of };
        w.below = (0..w.files.len() as u32).map(|f| w.weigh(w.bits(f))).collect();
        Ok(w)
    }

    fn bits(&self, f: u32) -> &[u64] {
        &self.sees.bits[f as usize * self.sees.width..(f as usize + 1) * self.sees.width]
    }

    fn weigh(&self, bits: &[u64]) -> f64 {
        each(bits).map(|f| self.hours[f as usize]).sum()
    }

    pub fn all(&self, f: u32) -> std::ops::Range<u32> {
        self.from[f as usize]..self.from[f as usize + 1]
    }

    pub fn item(&self, d: u32) -> &crate::source::Item {
        let f = self.file[d as usize] as usize;
        &self.files[f].items[(d - self.from[f]) as usize]
    }

    pub fn name(&self, d: u32) -> String {
        let i = self.item(d);
        if i.names.is_empty() { format!("(line {})", i.first_line) } else { i.names.join(" ") }
    }

    pub fn path(&self, f: u32) -> &str {
        &self.files[f as usize].path
    }

    pub fn state(&self) -> State {
        let mut users = vec![vec![]; self.file.len()];
        let mut members: HashMap<u32, Vec<u32>> = HashMap::new();
        for d in 0..self.file.len() as u32 {
            if self.class[d as usize] != NONE && self.used[d as usize] { members.entry(self.class[d as usize]).or_default().push(d); }
            self.needs[d as usize].iter().for_each(|&q| users[q as usize].push(d));
        }
        members.retain(|_, v| v.len() > 1);
        State { gone: vec![false; self.file.len()], users, needs: self.needs.clone(), members }
    }

    pub fn others<'a>(&'a self, s: &'a State, d: u32) -> impl Iterator<Item = u32> + 'a {
        s.members.get(&self.class[d as usize]).into_iter().flatten().copied().filter(move |&t| t != d && !s.gone[t as usize])
    }

    /// The equal of `d` that all of `by` can cite without a circle: one that they see already, else one with few files below.
    fn equal(&self, s: &State, d: u32, by: &[u32], inside: &HashSet<u32>) -> Option<u32> {
        if self.frozen[d as usize] { return None }
        let allowed = |t: &u32| {
            let h = self.file[*t as usize];
            !inside.contains(&h) && by.iter().all(|&u| if self.file[u as usize] == h { *t < u } else { !self.sees.has(h, self.file[u as usize]) })
        };
        self.others(s, d).filter(allowed).min_by_key(|&t| {
            let h = self.file[t as usize];
            let seen = by.iter().all(|&u| self.sees.has(self.file[u as usize], h));
            (!seen, self.item(t).private, (self.below[h as usize] * 1e6) as u64, t)
        })
    }

    /// What happens when the files `set` go and the files `untouched` are not written.
    pub fn ask(&self, s: &State, set: &[u32], untouched: &dyn Fn(u32) -> bool) -> Answer {
        let inside: HashSet<u32> = set.iter().copied().collect();
        let mut a = Answer { set: set.to_vec(), ..Default::default() };
        let mut todo = vec![];
        for d in set.iter().flat_map(|&f| self.all(f)) {
            if s.gone[d as usize] { continue }
            if !self.used[d as usize] { if self.item(d).command != Command::Context { a.unused += u64::from(self.lines[d as usize]); } continue }
            a.lines += u64::from(self.lines[d as usize]);
            let by: Vec<u32> = s.users[d as usize].iter().copied().filter(|&u| !inside.contains(&self.file[u as usize])).collect();
            if by.is_empty() {
                if self.frozen[d as usize] { todo.push(d); }
                continue;
            }
            a.named += 1;
            let (kept, moved): (Vec<u32>, Vec<u32>) = by.into_iter().partition(|&u| untouched(self.file[u as usize]));
            let to = self.equal(s, d, &moved, &inside);
            a.with_equal += usize::from(to.is_some());
            match to {
                Some(t) if !moved.is_empty() => { a.cited.insert(d, t); a.users.extend(moved.iter().map(|&u| self.file[u as usize])); }
                None if !moved.is_empty() => todo.push(d),
                _ => {}
            }
            if !kept.is_empty() { a.untouched.extend(kept.iter().map(|&u| self.file[u as usize])); todo.push(d); }
        }
        while let Some(d) = todo.pop() {
            if !a.stays.insert(d) { continue }
            for &q in s.needs[d as usize].iter().filter(|q| inside.contains(&self.file[**q as usize]) && !s.gone[**q as usize] && !a.stays.contains(q)) {
                match self.equal(s, q, &[d], &inside) {
                    Some(t) => { a.cited.insert(q, t); }
                    None => todo.push(q),
                }
            }
        }
        a.lines -= a.stays.iter().map(|&d| u64::from(self.lines[d as usize])).sum::<u64>();
        a.written = a.stays.iter().map(|&d| self.file[d as usize]).collect();
        for &f in set {
            if !a.written.contains(&f) && !s.gone.get(self.from[f as usize] as usize).copied().unwrap_or(false) {
                // a file that an untouched one imports stays as a list of imports
                if self.importers[f as usize].iter().all(|i| inside.contains(i) || a.users.contains(i)) { a.whole.insert(f); } else { a.written.insert(f); }
            }
        }
        let mut tree = vec![0u64; self.sees.width];
        let homes: BTreeSet<u32> = a.cited.values().map(|&t| self.file[t as usize]).collect();
        for &f in a.users.iter().chain(&a.written).chain(&homes) { tree.iter_mut().zip(self.bits(f)).for_each(|(x, y)| *x |= y); }
        a.whole.iter().for_each(|&f| tree[f as usize / 64] &= !(1 << (f % 64)));
        a.tree = tree.iter().map(|x| x.count_ones() as usize).sum();
        a.hours = self.weigh(&tree);
        a
    }

    /// The best of a few answers: users with many hours below them may be left alone.
    fn quick(&self, s: &State, set: &[u32]) -> Answer {
        let mut best = self.ask(s, set, &|_| false);
        for limit in [10.0, 3.0, 1.0, 0.3] {
            if best.users.iter().any(|&u| self.below[u as usize] > limit) {
                let a = self.ask(s, set, &|u| self.below[u as usize] > limit);
                if a.value() > best.value() { best = a }
            }
        }
        best
    }

    /// User by user, then file by file.
    fn careful(&self, s: &State, set: &[u32]) -> Answer {
        let mut best = self.quick(s, set);
        for _ in 0..2 {
            let mut order: Vec<u32> = best.users.iter().chain(&best.untouched).copied().collect();
            order.sort_by(|a, b| self.below[*b as usize].total_cmp(&self.below[*a as usize]));
            for u in order.into_iter().take(60) {
                let mut k = best.untouched.clone();
                if !k.remove(&u) { k.insert(u); }
                let a = self.ask(s, &best.set, &|f| k.contains(&f));
                if a.value() > best.value() { best = a }
            }
            if best.set.len() > 1 && best.set.len() <= 80 {
                for f in best.set.clone() {
                    let less: Vec<u32> = best.set.iter().copied().filter(|&g| g != f).collect();
                    let k = best.untouched.clone();
                    let a = self.ask(s, &less, &|f| k.contains(&f));
                    if a.value() > best.value() || less.len() > 1 && a.value() == best.value() { best = a }
                }
            }
        }
        best
    }

    fn share(&self, s: &State, f: u32, inside: &HashSet<u32>) -> (u64, u64, u64) {
        let (mut all, mut with, mut mutual) = (0, 0, 0);
        for d in self.all(f).filter(|&d| self.used[d as usize] && !s.gone[d as usize]) {
            let n = u64::from(self.lines[d as usize]);
            all += n;
            let mut o = self.others(s, d).peekable();
            if o.peek().is_none() { continue }
            let mut outside = false;
            let mut within = false;
            o.for_each(|t| if self.file[t as usize] == f {} else if inside.contains(&self.file[t as usize]) { within = true } else { outside = true });
            if outside { with += n }
            if within && !outside { mutual += n }
        }
        (all, with, mutual)
    }

    /// From one file on: next those that use it or serve only it, and have equals of their own. The best state on the way counts.
    fn grow(&self, s: &State, seed: u32) -> Answer {
        let (mut set, mut inside) = (vec![seed], HashSet::from([seed]));
        let mut best = self.quick(s, &set);
        let (mut since, mut barred) = (0, HashSet::new());
        while set.len() < 400 && since < 25 {
            let mut near: HashMap<u32, usize> = HashMap::new();
            for d in set.iter().flat_map(|&f| self.all(f)).filter(|&d| self.used[d as usize] && !s.gone[d as usize]) {
                for &x in s.needs[d as usize].iter().chain(&s.users[d as usize]) {
                    let f = self.file[x as usize];
                    if !inside.contains(&f) && !barred.contains(&f) { *near.entry(f).or_default() += 1; }
                }
            }
            let mut order: Vec<(usize, u32)> = near.into_iter().map(|(f, n)| (n, f)).collect();
            order.sort_unstable_by(|a, b| b.cmp(a));
            let room = 1 + set.len() / 8;
            let mut put = vec![];
            for (_, f) in order.into_iter().take(300) {
                let (all, with, mutual) = self.share(s, f, &inside);
                let serves = || self.all(f).filter(|&d| self.used[d as usize] && !s.gone[d as usize]).all(|d| !self.frozen[d as usize] && s.users[d as usize].iter().all(|&u| inside.contains(&self.file[u as usize]) || self.file[u as usize] == f));
                if all > 0 && 3 * mutual < all && (2 * with >= all || serves()) { put.push(f); if put.len() == room { break } } else if 2 * with < all && mutual * 3 >= all { barred.insert(f); }
            }
            if put.is_empty() { break }
            inside.extend(&put);
            set.extend(put);
            let a = self.quick(s, &set);
            if a.value() > best.value() { best = a; since = 0 } else { since += 1 }
        }
        best
    }

    pub fn apply(&self, s: &mut State, a: &Answer) {
        let inside: HashSet<u32> = a.set.iter().copied().collect();
        for (&d, &t) in &a.cited {
            let moved: Vec<u32> = s.users[d as usize].iter().copied().filter(|&u| a.stays.contains(&u) || !inside.contains(&self.file[u as usize]) && !a.untouched.contains(&self.file[u as usize])).collect();
            for &u in &moved {
                let n = &mut s.needs[u as usize];
                n.retain(|&q| q != d && q != t);
                n.push(t);
            }
            s.users[t as usize].extend(moved);
        }
        for d in a.set.iter().flat_map(|&f| self.all(f)).filter(|d| !a.stays.contains(d)) { s.gone[d as usize] = true; }
        let touched: HashSet<u32> = a.set.iter().flat_map(|&f| self.all(f)).flat_map(|d| self.needs[d as usize].iter().copied()).chain(a.cited.values().copied()).collect();
        for q in touched {
            let gone = &s.gone;
            s.users[q as usize].retain(|&u| !gone[u as usize]);
            s.users[q as usize].sort_unstable();
            s.users[q as usize].dedup();
        }
    }

    /// Files that a circle of imports would go through once every user imports the homes of what it cites.
    fn circle(&self, a: &Answer) -> bool {
        let homes: BTreeSet<u32> = a.cited.values().map(|&t| self.file[t as usize]).collect();
        let edited: BTreeSet<u32> = a.users.union(&a.written).copied().collect();
        let mut next: HashMap<u32, BTreeSet<u32>> = HashMap::new();
        for &h in &homes { next.insert(h, edited.iter().copied().filter(|&e| e != h && self.sees.has(h, e)).collect()); }
        let mut to: HashMap<u32, BTreeSet<u32>> = HashMap::new();
        for (&d, &t) in &a.cited {
            for &e in &edited { if self.all(e).any(|u| self.needs[u as usize].binary_search(&d).is_ok()) && self.file[t as usize] != e { to.entry(e).or_default().insert(self.file[t as usize]); } }
        }
        // a circle: home sees edited, edited cites home, ...
        edited.iter().any(|&start| {
            let (mut seen, mut todo) = (HashSet::new(), vec![start]);
            while let Some(e) = todo.pop() {
                for h in to.get(&e).into_iter().flatten() { for &x in next.get(h).into_iter().flatten() { if x == start { return true } if seen.insert(x) { todo.push(x) } } }
            }
            false
        })
    }

    /// Longest common folder, and how many of the files lie below it.
    fn folder(&self, set: impl Iterator<Item = u32>, depth: usize) -> String {
        let mut n: BTreeMap<String, usize> = BTreeMap::new();
        set.for_each(|f| *n.entry(self.path(f).split('/').rev().skip(1).collect::<Vec<_>>().into_iter().rev().take(depth).collect::<Vec<_>>().join("/")).or_default() += 1);
        let mut v: Vec<_> = n.into_iter().collect();
        v.sort_by(|a, b| b.1.cmp(&a.1));
        let more = if v.len() > 2 { format!(" and {} more", v.len() - 2) } else { String::new() };
        v.into_iter().take(2).map(|(k, n)| format!("{k} ({n})")).collect::<Vec<_>>().join(", ") + &more
    }

    fn row(&self, a: &Answer) -> String {
        let frame: u64 = a.whole.iter().map(|&f| code_lines(&self.files[f as usize].code) as u64 - self.all(f).filter(|&d| self.item(d).command != Command::Context).map(|d| u64::from(self.lines[d as usize])).sum::<u64>().min(code_lines(&self.files[f as usize].code) as u64)).sum();
        let homes: BTreeSet<u32> = a.cited.values().map(|&t| self.file[t as usize]).collect();
        let twins: u64 = a.set.iter().flat_map(|&f| self.all(f)).filter(|&d| self.used[d as usize] && !a.stays.contains(&d) && a.cited.contains_key(&d)).map(|d| u64::from(self.lines[d as usize])).sum();
        format!("{:.0}\t{}\t{}\t{frame}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{:.2}\t{}\t{}\t{}\t{}", a.lines as f64 / a.hours.max(1e-3), a.lines, a.unused, a.set.len(), a.whole.len(), a.users.len() + a.written.len(), a.untouched.len(), a.named, a.with_equal, a.stays.len(), a.tree, a.hours, twins, if self.circle(a) { "circle" } else { "" }, self.folder(a.set.iter().copied(), 9), self.folder(homes.into_iter(), 9))
    }
}

const HEAD: &str = "lines per hour\tlines of used code\tunused code there\tframe lines\tfiles\tgo whole\twritten\tusers left alone\tnames used outside\tof them with an equal\tdeclarations that stay\tcompiled\thours\tlines of cited names\tcircle\tfolders\tfolders of the equals";

pub fn each(bits: &[u64]) -> impl Iterator<Item = u32> + '_ {
    bits.iter().enumerate().flat_map(|(i, &w)| std::iter::successors((w != 0).then_some(w), |w| Some(w & (w - 1)).filter(|w| *w != 0)).map(move |w| i as u32 * 64 + w.trailing_zeros()))
}

/// A set given as a file with one path per line (`@LIST`), a file, or a folder.
fn read_set(w: &World, arg: &str) -> Res<Vec<u32>> {
    let set: Vec<u32> = match arg.strip_prefix('@') {
        Some(list) => std::fs::read_to_string(list)?.lines().filter_map(|l| w.of.get(l.trim()).copied()).collect(),
        None => w.files.iter().enumerate().filter(|(_, f)| f.path == arg || f.path.strip_prefix(arg.trim_end_matches('/')).is_some_and(|r| r.starts_with('/'))).map(|(i, _)| i as u32).collect(),
    };
    if set.is_empty() { Err(format!("no file of the source in {arg}").into()) } else { Ok(set) }
}

/// The tables for one set: `N.names.tsv`, `N.files.tsv`, `N.stays.tsv`, `N.tree.txt`.
fn detail(w: &World, s: &State, a: &Answer, out: &Path, n: usize) -> Res {
    let _ = s;
    let put = |name: &str, text: String| std::fs::write(out.join(format!("{n:03}.{name}")), text);
    let inside: HashSet<u32> = a.set.iter().copied().collect();
    let mut names = String::from("lines\tfile\tline\tname\tequal: file\tline\tname\tprivate\tcites through\tfiles that use it\n");
    for (&d, &t) in &a.cited {
        let by: BTreeSet<&str> = s.users[d as usize].iter().map(|&u| (u, w.file[u as usize])).filter(|(u, f)| a.stays.contains(u) || !inside.contains(f) && !a.untouched.contains(f)).map(|(_, f)| w.path(f)).collect();
        // an outside declaration below it whose equal the other copy cites
        let through = w.needs[d as usize].iter().filter(|q| !inside.contains(&w.file[**q as usize]) && w.needs[t as usize].binary_search(q).is_err() && w.others(s, **q).any(|o| w.needs[t as usize].binary_search(&o).is_ok())).count();
        writeln!(names, "{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{through}\t{}", w.lines[d as usize], w.path(w.file[d as usize]), w.item(d).first_line, w.name(d), w.path(w.file[t as usize]), w.item(t).first_line, w.name(t), u8::from(w.item(t).private), by.into_iter().collect::<Vec<_>>().join(" "))?;
    }
    put("names.tsv", names)?;
    put("stays.tsv", a.stays.iter().map(|&d| format!("{}\t{}\t{}\t{}\t{}\t{}\n", w.path(w.file[d as usize]), w.item(d).first_line, w.item(d).last_line, w.name(d), w.lines[d as usize], u8::from(w.frozen[d as usize]))).collect())?;
    // unused code outside that may name something here, and commands that leave no trace in a proof
    let ends: HashSet<&str> = a.set.iter().flat_map(|&f| w.all(f)).filter(|d| !a.stays.contains(d)).flat_map(|d| w.item(d).names.iter()).map(|n| crate::compare::last_part(n)).collect();
    let mut set_bits = vec![0u64; w.sees.width];
    a.whole.iter().for_each(|&f| set_bits[f as usize / 64] |= 1 << (f % 64));
    let mut files = String::new();
    let homes: BTreeSet<u32> = a.cited.values().map(|&t| w.file[t as usize]).collect();
    let (mut above, mut idle) = (0, 0);
    for f in 0..w.files.len() as u32 {
        let lines = code_lines(&w.files[f as usize].code);
        if inside.contains(&f) {
            let meta = w.all(f).filter(|&d| w.item(d).command == Command::Meta || w.item(d).command == Command::Context && w.files[f as usize].code[w.item(d).start..w.item(d).end].trim_start().starts_with("attribute")).count();
            writeln!(files, "{}\t{lines}\t{}\t{meta} notations and attributes", if a.whole.contains(&f) { "goes" } else { "set, written" }, w.path(f))?;
        } else if a.users.contains(&f) { writeln!(files, "user, written\t{lines}\t{}\t", w.path(f))?;
        } else if a.untouched.contains(&f) { writeln!(files, "user, left alone\t{lines}\t{}\t{:.2} hours below", w.path(f), w.below[f as usize])?;
        } else if homes.contains(&f) { writeln!(files, "home of an equal\t{lines}\t{}\t", w.path(f))?; }
        if a.lines < 300 || inside.contains(&f) || w.bits(f).iter().zip(&set_bits).all(|(x, y)| x & y == 0) { continue }
        above += 1;
        for d in w.all(f).filter(|&d| !w.used[d as usize] && w.item(d).command != Command::Context) {
            let said: BTreeSet<&str> = w.files[f as usize].code[w.item(d).start..w.item(d).end].split(|c| !in_word(c)).filter(|x| x.len() > 3 && ends.contains(x)).collect();
            if !said.is_empty() { idle += 1; if idle <= 2000 { writeln!(files, "unused code that may name it\t{}\t{}\t{}: {}", w.lines[d as usize], w.path(f), w.name(d), said.into_iter().take(5).collect::<Vec<_>>().join(" "))?; } }
        }
        if !a.users.contains(&f) && w.files[f as usize].imports.iter().any(|m| a.whole.iter().any(|&g| w.files[g as usize].module == *m)) { writeln!(files, "imports it\t{lines}\t{}\t", w.path(f))?; }
    }
    writeln!(files, "sum: files above\t{above}\t\tunused declarations there that may name it {idle}")?;
    put("files.tsv", files)?;
    let mut tree = vec![0u64; w.sees.width];
    for &f in a.users.iter().chain(&a.written).chain(&homes) { tree.iter_mut().zip(w.bits(f)).for_each(|(x, y)| *x |= y); }
    let mut tree: Vec<&str> = each(&tree).filter(|f| !a.whole.contains(f)).map(|f| w.path(f)).collect();
    tree.sort_unstable();
    put("tree.txt", tree.join("\n") + "\n")?;
    Ok(())
}

/// The finished edits of all sets in `edits.json` (edits.rs): what `auto` carries out.
fn finish(w: &World, s: &State, picked: &[Answer], ilean: Option<&str>, numbers: &str, out: &Path) -> Res {
    let files: BTreeSet<&str> = picked.iter().flat_map(|a| &a.set).map(|&f| w.files[f as usize].module.as_str()).collect();
    let lean = ilean.map_or(Ok(Default::default()), |d| crate::edits::ranges(d, &files))?;
    let mut writer = crate::edits::Writer::new(w, picked, lean);
    let sets = writer.write(s, picked, |ask| {
        let mut there: HashSet<String> = w.files.iter().flat_map(|f| &f.items).flat_map(|i| &i.names).filter(|n| ask.contains(*n)).cloned().collect();
        there.extend(std::fs::read_to_string(numbers)?.lines().filter_map(|l| l.split('\t').nth(2)).filter(|n| ask.contains(*n)).map(String::from));
        Ok(there)
    })?;
    let held = sets.iter().filter(|s| !s.held.is_empty()).count();
    println!("edits.json: sets {}, held {held}, places {}, files that go {}", sets.len(), sets.iter().map(|s| s.places.len()).sum::<usize>(), sets.iter().map(|s| s.goes.len()).sum::<usize>());
    let all: Vec<_> = sets.iter().enumerate().map(|(n, s)| writer.json(&format!("set {n:03}"), s)).collect();
    std::fs::write(out.join("edits.json"), serde_json::to_string_pretty(&all)?)?;
    Ok(())
}

/// `args`: sets to ask about; `--first=SET` goes before everything else; without sets all of the source is searched.
pub fn stretch(repo: &str, revision: &str, numbers: &str, graph: &str, statuses: &str, out: &str, args: &[&str]) -> Res {
    let clock = std::time::Instant::now();
    let w = World::read(repo, revision, Path::new(numbers), Path::new(graph), Path::new(statuses))?;
    let (out, mut s) = (Path::new(out), w.state());
    std::fs::create_dir_all(out)?;
    eprintln!("read in {:?}", clock.elapsed());
    let mut table = format!("n\t{HEAD}\n");
    let mut first = 0;
    for arg in args.iter().filter_map(|a| a.strip_prefix("--first=")) {
        let a = w.careful(&s, &read_set(&w, arg)?);
        writeln!(table, "first {first}\t{}", w.row(&a))?;
        w.apply(&mut s, &a);
        first += 1;
    }
    let sets: Vec<&&str> = args.iter().filter(|a| !a.starts_with("--")).collect();
    let finished = args.contains(&"--edits");
    let write = |s: &State, picked: &[Answer]| finish(&w, s, picked, args.iter().find_map(|a| a.strip_prefix("--ilean=")), numbers, out);
    if !sets.is_empty() {
        let mut picked = vec![];
        for (n, arg) in sets.iter().enumerate() {
            let set = read_set(&w, arg)?;
            for (kind, a) in [("all users written", w.ask(&s, &set, &|_| false)), ("best", w.careful(&s, &set))] {
                writeln!(table, "{n} {kind}\t{}", w.row(&a))?;
                if kind == "best" {
                    detail(&w, &s, &a, out, n)?;
                    if finished { w.apply(&mut s, &a); picked.push(a); }
                }
            }
        }
        print!("{table}");
        std::fs::write(out.join("asked.tsv"), table)?;
        if finished { write(&s, &picked)?; }
        return Ok(());
    }
    // seeds: files with equals elsewhere, and folders
    let none = HashSet::new();
    let mut seeds: Vec<(u64, u32)> = (0..w.files.len() as u32).map(|f| (w.share(&s, f, &none).1, f)).filter(|x| x.0 >= 15).collect();
    seeds.sort_unstable_by(|a, b| b.cmp(a));
    let mut folders: BTreeMap<&str, (u64, Vec<u32>)> = BTreeMap::new();
    let with: HashMap<u32, u64> = seeds.iter().map(|x| (x.1, x.0)).collect();
    for f in 0..w.files.len() as u32 {
        let p = w.path(f);
        for (i, _) in p.match_indices('/') { let e = folders.entry(&p[..i]).or_default(); e.0 += with.get(&f).unwrap_or(&0); e.1.push(f); }
    }
    let folders: Vec<Vec<u32>> = folders.into_values().filter(|(n, v)| *n >= 60 && v.len() > 1 && v.len() < 4000).map(|x| x.1).collect();
    eprintln!("seeds {}, folders {}", seeds.len(), folders.len());
    let covered: Vec<AtomicBool> = (0..w.files.len()).map(|_| AtomicBool::new(false)).collect();
    let (next, jobs) = (AtomicUsize::new(0), folders.len() + seeds.len());
    let mut found: Vec<Answer> = std::thread::scope(|scope| {
        let run = || {
            let mut own = vec![];
            loop {
                let k = next.fetch_add(1, Ordering::Relaxed);
                if k >= jobs { return own }
                let a = if k < folders.len() { w.quick(&s, &folders[k]) } else {
                    let seed = seeds[k - folders.len()].1;
                    if covered[seed as usize].load(Ordering::Relaxed) { continue }
                    let a = w.grow(&s, seed);
                    if a.value() > 0.0 { a.set.iter().for_each(|&f| covered[f as usize].store(true, Ordering::Relaxed)); }
                    a
                };
                if a.value() > 0.0 { own.push(a) }
            }
        };
        let threads: Vec<_> = (0..THREADS).map(|_| scope.spawn(run)).collect();
        threads.into_iter().flat_map(|t| t.join().expect("a searching thread does not panic")).collect()
    });
    eprintln!("{} sets are worth it, {:?}", found.len(), clock.elapsed());
    // best first; what a set is worth can only be known after those before it
    let mut picked: Vec<Answer> = vec![];
    found.sort_by(|a, b| a.value().total_cmp(&b.value()));
    while let Some(a) = found.pop() {
        let set: Vec<u32> = a.set.iter().copied().filter(|&f| w.all(f).any(|d| w.used[d as usize] && !s.gone[d as usize])).collect();
        if set.is_empty() { continue }
        let now = w.quick(&s, &set);
        if now.value() <= 0.0 { continue }
        if found.last().is_some_and(|b| b.value() > now.value() + 1.0) {
            let at = found.partition_point(|b| b.value() < now.value());
            found.insert(at, now);
            continue;
        }
        let now = w.careful(&s, &set);
        detail(&w, &s, &now, out, picked.len())?;
        w.apply(&mut s, &now);
        picked.push(now);
    }
    let mut order: Vec<usize> = (0..picked.len()).collect();
    order.sort_by(|&a, &b| (picked[b].lines as f64 / picked[b].hours).total_cmp(&(picked[a].lines as f64 / picked[a].hours)));
    for i in order { writeln!(table, "{i:03}\t{}", w.row(&picked[i]))?; }
    let (mut tree, mut gone) = (vec![0u64; w.sees.width], 0);
    for a in &picked {
        for &f in a.users.iter().chain(&a.written).chain(&a.cited.values().map(|&t| w.file[t as usize]).collect::<BTreeSet<_>>()) { tree.iter_mut().zip(w.bits(f)).for_each(|(x, y)| *x |= y); }
        gone += a.whole.len();
    }
    println!("sets {}, lines of used code {}, unused code there {}, files that go {gone}, one tree for all: {} files, {:.1} hours; {:?}", picked.len(), picked.iter().map(|a| a.lines).sum::<u64>(), picked.iter().map(|a| a.unused).sum::<u64>(), tree.iter().map(|x| x.count_ones()).sum::<u32>(), w.weigh(&tree), clock.elapsed());
    std::fs::write(out.join("list.tsv"), table)?;
    if finished { write(&s, &picked)?; }
    Ok(())
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;

    /// Files with their text; for each declaration in the order of the text: those it cites, and its class (the same number: equal). `import` and other
    /// commands without a declaration are items as well, so declaration 3 need not be item 3: `World::at` gives the item.
    pub(crate) fn world(files: &[(&str, &str)], needs: &[&[u32]], class: &[u32]) -> World {
        let files: Vec<SourceFile> = files.iter().map(|(p, t)| crate::source::read(p, t.to_string())).collect();
        let sees = Sees::new(&files).unwrap();
        let mut from = vec![0];
        files.iter().for_each(|f| from.push(from[from.len() - 1] + f.items.len() as u32));
        let file: Vec<u32> = files.iter().enumerate().flat_map(|(f, s)| s.items.iter().map(move |_| f as u32)).collect();
        let n = file.len();
        let at: Vec<usize> = files.iter().flat_map(|f| &f.items).enumerate().filter(|(_, i)| i.command != Command::Context).map(|x| x.0).collect();
        assert_eq!((at.len(), at.len()), (needs.len(), class.len()), "declarations in the text");
        let (mut all_needs, mut all_class, mut used) = (vec![vec![]; n], vec![NONE; n], vec![false; n]);
        for (k, &i) in at.iter().enumerate() {
            all_needs[i] = needs[k].iter().map(|&q| at[q as usize] as u32).collect();
            (all_class[i], used[i]) = (class[k], true);
        }
        let importers = files.iter().map(|g| (0..files.len() as u32).filter(|&f| files[f as usize].imports.contains(&g.module)).collect()).collect();
        let of = files.iter().enumerate().map(|(i, f)| (f.path.clone(), i as u32)).collect();
        World { hours: vec![1.0; files.len()], below: vec![1.0; files.len()], sees, from, file, lines: vec![1; n], used, frozen: vec![false; n], needs: all_needs, class: all_class, importers, of, files }
    }

    /// The item with this name.
    pub(crate) fn at(w: &World, name: &str) -> u32 {
        (0..w.file.len() as u32).find(|&d| w.item(d).names.iter().any(|n| n == name)).unwrap()
    }

    const A: (&str, &str) = ("A.lean", "theorem a0 : True := trivial\ntheorem a1 : True := a0\n");
    const B: (&str, &str) = ("B.lean", "theorem b1 : True := trivial\n");
    const U: (&str, &str) = ("U.lean", "import A\ntheorem u : True := a1\n");

    #[test]
    fn a_set_goes_when_what_others_use_has_an_equal() {
        let w = world(&[A, B, U], &[&[], &[0], &[], &[1]], &[NONE, 7, 7, NONE]);
        let a = w.ask(&w.state(), &[0], &|_| false);
        assert_eq!((a.cited, a.lines, a.stays.len()), (BTreeMap::from([(at(&w, "a1"), at(&w, "b1"))]), 2, 0));
        assert_eq!((a.whole, a.users), (BTreeSet::from([0]), BTreeSet::from([2])));
    }

    #[test]
    fn without_an_equal_it_stays_with_all_it_needs() {
        let w = world(&[A, B, U], &[&[], &[0], &[], &[1]], &[NONE, 7, 8, NONE]);
        let a = w.ask(&w.state(), &[0], &|_| false);
        assert_eq!((a.stays, a.lines, a.whole.len()), (BTreeSet::from([at(&w, "a0"), at(&w, "a1")]), 0, 0));
    }

    #[test]
    fn no_circle_through_the_home_of_the_equal() {
        let b = ("B.lean", "import U\ntheorem b1 : True := trivial\n");
        let w = world(&[A, b, U], &[&[], &[0], &[], &[1]], &[NONE, 7, 7, NONE]);
        assert_eq!(w.ask(&w.state(), &[0], &|_| false).cited.len(), 0);
    }

    #[test]
    fn a_user_left_alone_keeps_what_it_names() {
        let w = world(&[A, B, U], &[&[], &[0], &[], &[1]], &[NONE, 7, 7, NONE]);
        let a = w.ask(&w.state(), &[0], &|f| f == 2);
        assert_eq!((a.stays.len(), a.untouched), (2, BTreeSet::from([2])));
    }

    #[test]
    fn a_frozen_one_is_never_replaced() {
        let mut w = world(&[A, B, U], &[&[], &[0], &[], &[1]], &[NONE, 7, 7, NONE]);
        let a1 = at(&w, "a1") as usize;
        w.frozen[a1] = true;
        assert_eq!(w.ask(&w.state(), &[0], &|_| false).stays, BTreeSet::from([at(&w, "a0"), at(&w, "a1")]));
    }
}
