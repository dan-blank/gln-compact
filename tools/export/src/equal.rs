//! Which constants of a packed export are the same: definitions of the same type and value, theorems of the same statement, inductive types that agree in
//! everything, each time after everything that they cite has been merged. One pass from below finds all of them:
//! `Walk` refuses a constant that is cited before it has its number, and a number never changes later.
use crate::Res;
use crate::facts::{Map, NONE, Same, Walk, hash, numbers};
use crate::line::Kind;
use crate::pack::{LevelRow, Pack, Term};
use crate::source::{Command, Item, SourceFile};
use std::collections::{HashMap, HashSet};
use std::io::Write as _;
use std::path::Path;
use std::sync::atomic::{AtomicUsize, Ordering};

const THREADS: usize = 3;

/// The graph that `facts` wrote: for a constant what its statement cites, or what its value cites besides.
pub struct Cited {
    cited: memmap2::Mmap,
    ends: memmap2::Mmap,
}

impl Cited {
    pub fn open(dir: &Path) -> Res<Cited> {
        // SAFETY: `facts` has finished both files.
        let map = |name: &str| -> Res<memmap2::Mmap> { Ok(unsafe { memmap2::Mmap::map(&std::fs::File::open(dir.join(name))?)? }) };
        Ok(Cited { cited: map("cited")?, ends: map("cited.ends")? })
    }

    fn part(&self, k: usize) -> &[u32] {
        let ends: &[u64] = bytemuck::cast_slice(&self.ends);
        &bytemuck::cast_slice(&self.cited)[if k == 0 { 0 } else { ends[k - 1] as usize }..ends[k] as usize]
    }

    pub fn statement(&self, i: u32) -> &[u32] {
        self.part(2 * i as usize)
    }

    pub fn value(&self, i: u32) -> &[u32] {
        self.part(2 * i as usize + 1)
    }
}

/// What Lean's terms do not say about a structure or inductive type: the command, and the names of its fields and parents. Read from the text: the words
/// in front of the first bracket or colon of each line of the body that is not indented further.
pub fn shape(file: &SourceFile, item: &Item) -> Option<String> {
    let Command::Other(kind @ ("structure" | "class" | "inductive")) = item.command else { return None };
    let code = &file.code[item.start..item.end];
    let word = |w: &str| w.split(|c: char| c.is_whitespace() || "([{".contains(c)).next().unwrap_or("").rsplit('.').next().unwrap_or("").to_string();
    let (head, body) = [" where", " :="].iter().filter_map(|w| code.split_once(w)).min_by_key(|p| p.0.len()).unwrap_or((code, ""));
    let mut out = vec![kind.to_string()];
    if let Some((_, parents)) = head.split_once(" extends ") {
        let mut depth = 0;
        let split = |c: char| {
            depth += i32::from("([{".contains(c)) - i32::from(")]}".contains(c));
            c == ',' && depth == 0
        };
        out.extend(parents.split(split).map(|p| format!("to{}", word(p.trim()))));
    }
    let lines: Vec<&str> = body.lines().filter(|l| !l.trim().is_empty()).collect();
    let indent = |l: &str| l.len() - l.trim_start().len();
    let least = lines.iter().map(|l| indent(l)).min().unwrap_or(0);
    out.extend(lines.iter().filter(|l| indent(l) == least).map(|l| l.trim_start_matches([' ', '(', '{', '[', '|']).split([':', '(', '{', '[']).next().unwrap_or("").split_whitespace().collect::<Vec<_>>().join(" ")));
    Some(out.join(","))
}

/// The key of what stands in the rows `own`, one constant or an inductive type with all that comes with it, and the turned universe parameters of each.
fn key(walk: &mut Walk, pack: &Pack, own: std::ops::Range<u32>) -> Result<(u64, Vec<(u32, Vec<u32>)>), String> {
    walk.clear();
    let group = own.len() > 1;
    walk.own = if group { own.clone() } else { 0..0 };
    let mut parts = vec![];
    for i in own.clone() {
        let d = pack.decl(i);
        parts.extend([d.kind as u64, walk.term(d.ty)?.0]);
        if d.kind == Kind::Def {
            parts.push(walk.term(d.values[0])?.0);
        }
    }
    let mut turned = vec![];
    for i in own {
        let levels = pack.decl(i).levels;
        let mut places: Vec<u32> = (0..levels.len() as u32).collect();
        // one that is never mentioned comes last, in the order given
        places.sort_by_key(|&p| walk.params.iter().position(|&n| n == levels[p as usize]).unwrap_or(usize::MAX));
        parts.push(levels.len() as u64);
        if places.iter().enumerate().any(|(k, &p)| k as u32 != p) {
            turned.push((i, places));
        }
    }
    Ok((hash(&parts), turned))
}

/// A statement whose assumptions are put into an order that does not depend on how they are written: first those that the conclusion needs, as it meets
/// them, then the others by their hash. Two statements with the same hash are the same up to order; two that differ only in order may still get two hashes.
struct Order<'a> {
    pack: &'a Pack,
    by_name: &'a Map<u32>,
    same: &'a Same,
    params: Vec<u32>,
    /// While assumptions are compared, all universe parameters are alike.
    blind: bool,
    place: Vec<u32>,
    seen: HashMap<(u32, u32), u64>,
}

impl Order<'_> {
    fn level(&mut self, id: u32) -> u64 {
        match self.pack.level(id) {
            LevelRow::Zero => 1,
            LevelRow::Succ(a) => hash(&[2, self.level(a)]),
            LevelRow::Max(a, b) => {
                let (a, b) = (self.level(a), self.level(b));
                hash(&[3, a.min(b), a.max(b)])
            }
            LevelRow::Imax(a, b) => hash(&[4, self.level(a), self.level(b)]),
            LevelRow::Param(_) if self.blind => 5,
            LevelRow::Param(n) => {
                let k = self.params.iter().position(|&p| p == n).unwrap_or_else(|| {
                    self.params.push(n);
                    self.params.len() - 1
                });
                hash(&[5, k as u64])
            }
        }
    }

    /// `depth`: binders passed inside; a variable beyond them is an assumption and counts by its place.
    fn term(&mut self, id: u32, depth: u32) -> u64 {
        if let Some(&h) = self.seen.get(&(id, depth)) {
            return h;
        }
        let h = match self.pack.term(id) {
            Term::App(f, a) => hash(&[1, self.term(f, depth), self.term(a, depth)]),
            Term::Lam(t, b) => hash(&[2, self.term(t, depth), self.term(b, depth + 1)]),
            Term::Pi(t, b) => hash(&[3, self.term(t, depth), self.term(b, depth + 1)]),
            Term::Let(t, v, b) => hash(&[4, self.term(t, depth), self.term(v, depth), self.term(b, depth + 1)]),
            Term::Var(i) if i < depth => hash(&[5, i.into()]),
            Term::Var(i) => hash(&[11, self.place.get((i - depth) as usize).copied().unwrap_or(NONE).into()]),
            Term::Sort(l) => hash(&[6, self.level(l)]),
            Term::Const(name, start, len) => {
                let (decl, levels) = (self.by_name[&name], self.pack.list(start, len));
                let mut parts = vec![7, self.same.first[decl as usize].into()];
                let turned = self.same.turned.get(&decl);
                for k in 0..levels.len() {
                    parts.push(self.level(levels[turned.map_or(k, |t| t[k] as usize)]));
                }
                hash(&parts)
            }
            Term::Proj(name, i, of) => hash(&[8, self.same.first[self.by_name[&name] as usize].into(), i.into(), self.term(of, depth)]),
            Term::Nat(s) => hash(&[9, s.into()]),
            Term::Str(s) => hash(&[10, s.into()]),
        };
        self.seen.insert((id, depth), h);
        h
    }

    /// Gives places to the assumptions that the term mentions, as they are met; `above`: how many stand above it.
    fn meet(&self, id: u32, above: u32, met: &mut HashSet<(u32, u32)>, order: &mut Vec<u32>, place: &mut [u32]) {
        let mut stack = vec![(id, 0)];
        while let Some((id, depth)) = stack.pop() {
            if !met.insert((id, above.wrapping_sub(depth))) {
                continue;
            }
            match self.pack.term(id) {
                Term::App(a, b) => stack.extend([(b, depth), (a, depth)]),
                Term::Lam(a, b) | Term::Pi(a, b) => stack.extend([(b, depth + 1), (a, depth)]),
                Term::Let(a, b, c) => stack.extend([(c, depth + 1), (b, depth), (a, depth)]),
                Term::Proj(_, _, a) => stack.push((a, depth)),
                Term::Var(i) if i >= depth && i - depth < above => {
                    let slot = (above - 1 - (i - depth)) as usize;
                    if place[slot] == NONE {
                        place[slot] = order.len() as u32;
                        order.push(slot as u32);
                    }
                }
                _ => {}
            }
        }
    }

    fn at(&mut self, id: u32, above: u32, place: &[u32]) -> u64 {
        self.place = place[..above as usize].iter().rev().copied().collect();
        self.seen.clear();
        self.term(id, 0)
    }

    /// The hash that forgets the order, and the one that only forgets which side of a `max` stands first.
    fn both(&mut self, ty: u32) -> (u64, u64) {
        let (mut asked, mut goal) = (vec![], ty);
        while let Term::Pi(a, b) = self.pack.term(goal) {
            asked.push(a);
            goal = b;
        }
        let n = asked.len() as u32;
        self.params.clear();
        let plain = self.at(ty, 0, &[]);
        let (mut place, mut order, mut met) = (vec![NONE; asked.len()], vec![], HashSet::new());
        self.meet(goal, n, &mut met, &mut order, &mut place);
        let mut k = 0;
        loop {
            while k < order.len() {
                let s = order[k];
                self.meet(asked[s as usize], s, &mut met, &mut order, &mut place);
                k += 1;
            }
            self.blind = true;
            let next = (0..n).filter(|&s| place[s as usize] == NONE).map(|s| (self.at(asked[s as usize], s, &place), s)).min();
            self.blind = false;
            let Some((_, s)) = next else { break };
            place[s as usize] = order.len() as u32;
            order.push(s);
        }
        self.params.clear();
        let mut parts = vec![self.at(goal, n, &place)];
        for &s in &order {
            parts.push(self.at(asked[s as usize], s, &place));
        }
        (hash(&parts), plain)
    }
}

/// `work` on every row in `THREADS` threads, each with its own `with`; the order of the rows stays.
fn spread<T: Sync, W, R: Send>(rows: &[T], with: impl Fn() -> W + Sync, work: impl Fn(&mut W, &T) -> R + Sync) -> Vec<R> {
    if rows.len() < 64 {
        let mut w = with();
        return rows.iter().map(|r| work(&mut w, r)).collect();
    }
    let (next, size) = (AtomicUsize::new(0), (rows.len() / 64).clamp(1, 256));
    let mut parts: Vec<(usize, Vec<R>)> = std::thread::scope(|scope| {
        let run = || {
            let (mut w, mut out) = (with(), vec![]);
            loop {
                let k = next.fetch_add(1, Ordering::Relaxed);
                let Some(part) = rows.chunks(size).nth(k) else { return out };
                out.push((k, part.iter().map(|r| work(&mut w, r)).collect()));
            }
        };
        let running: Vec<_> = (0..THREADS).map(|_| std::thread::Builder::new().stack_size(1 << 28).spawn_scoped(scope, run).expect("a thread starts")).collect();
        running.into_iter().flat_map(|t| t.join().expect("a counting thread does not panic")).collect()
    });
    parts.sort_unstable_by_key(|p| p.0);
    parts.into_iter().flat_map(|p| p.1).collect()
}

/// Writes `numbers.tsv`: number, kind, name, first constant that is the same, for theorems of the source text the two hashes of `Order::both`, and for
/// inductive types the first one that is the same if names of fields do not count. `files`: the text that the export was made from.
pub fn equal(pack: &Path, graph: &Path, files: &[SourceFile], out: &Path) -> Res {
    let (pack, graph) = (&Pack::open(pack)?, Cited::open(graph)?);
    let (by_name, n) = (&numbers(pack)?, pack.decls());
    let shapes: HashMap<&str, String> = files.iter().flat_map(|f| f.items.iter().filter_map(move |i| Some((i.names.first()?.as_str(), shape(f, i)?)))).collect();
    // What has a number of its own, by how far it stands above what cites nothing.
    let mut same = Same { first: vec![NONE; n as usize], turned: Map::default() };
    let (mut height, mut layers) = (vec![0u32; n as usize], Vec::<Vec<std::ops::Range<u32>>>::new());
    let mut i = 0;
    while i < n {
        let d = pack.decl(i);
        let end = (i + 1..n).find(|&j| pack.decl(j).group != d.group).unwrap_or(n);
        let end = if d.kind == Kind::Inductive { end } else { i + 1 };
        let mut own = 0;
        for j in i..end {
            let value: &[u32] = if d.kind == Kind::Theorem { &[] } else { graph.value(j) };
            for &c in graph.statement(j).iter().chain(value).filter(|c| !(i..end).contains(c)) {
                if c > i {
                    return Err(format!("{} cites a later constant", pack.name(d.name)).into());
                }
                own = own.max(height[c as usize] + 1);
            }
        }
        let one = (i..end).filter(|&j| pack.decl(j).kind == Kind::Inductive).count() == 1;
        if matches!(d.kind, Kind::Theorem | Kind::Def) || d.kind == Kind::Inductive && one {
            layers.resize(layers.len().max(own as usize + 1), vec![]);
            layers[own as usize].push(i..end);
        } else {
            (i..end).for_each(|j| same.first[j as usize] = j);
        }
        (i..end).for_each(|j| height[j as usize] = own);
        i = end;
    }
    println!("constants {n} layers {} shapes {}", layers.len(), shapes.len());
    let (mut keys, mut loose) = (HashMap::<(u64, String), u32>::new(), Map::<u32>::default());
    let mut by_loose = HashMap::<u64, u32>::new();
    for layer in &layers {
        let found = spread(layer, || Walk::new(pack, by_name, &same), |walk, own| key(walk, pack, own.clone()));
        for (own, found) in layer.iter().zip(found) {
            let (key, turned) = found?;
            let name = if own.len() > 1 { pack.name(pack.decl(own.start).name) } else { String::new() };
            // without a text (a library, or made by Lean) a structure is only the same as itself
            let ends: Vec<String> = own.clone().skip(1).map(|j| pack.name(pack.decl(j).name).rsplit('.').next().unwrap_or("").to_string()).collect();
            let shape = if own.len() > 1 { shapes.get(name.as_str()).map(|s| format!("{s} {}", ends.join(","))) } else { Some(String::new()) };
            let first = shape.map_or(own.start, |s| *keys.entry((key, s)).or_insert(own.start));
            if own.len() > 1 {
                loose.insert(own.start, *by_loose.entry(key).or_insert(own.start));
            }
            own.clone().for_each(|i| same.first[i as usize] = first + (i - own.start));
            same.turned.extend(turned);
        }
    }
    println!("numbered; classes of several {}; with turned universe parameters {}", { let mut f: Vec<u32> = same.first.iter().enumerate().filter(|(i, f)| *i as u32 != **f).map(|x| *x.1).collect(); f.sort_unstable(); f.dedup(); f.len() }, same.turned.len());
    let named: HashSet<&str> = files.iter().flat_map(|f| &f.items).filter(|i| i.command == Command::Theorem).flat_map(|i| &i.names).map(String::as_str).collect();
    let mut wanted: Vec<u32> = (0..n).filter(|&i| pack.decl(i).kind == Kind::Theorem).filter(|&i| {
        let name = pack.name(pack.decl(i).name);
        named.contains(name.strip_prefix("_private.").and_then(|r| r.split_once(".0.")).map_or(name.as_str(), |r| r.1))
    }).map(|i| same.first[i as usize]).collect();
    wanted.sort_unstable();
    wanted.dedup();
    let both = spread(&wanted, || Order { pack, by_name, same: &same, params: vec![], blind: false, place: vec![], seen: HashMap::new() }, |o, &i| o.both(pack.decl(i).ty));
    let both: HashMap<u32, (u64, u64)> = wanted.iter().copied().zip(both).collect();
    let mut tsv = std::io::BufWriter::new(std::fs::File::create(out.join("numbers.tsv"))?);
    for i in 0..n {
        let (d, first) = (pack.decl(i), same.first[i as usize]);
        let (order, level) = both.get(&first).filter(|_| d.kind == Kind::Theorem).map_or(Default::default(), |b| (format!("{:016x}", b.0), format!("{:016x}", b.1)));
        writeln!(tsv, "{i}\t{}\t{}\t{first}\t{order}\t{level}\t{}", d.kind.text(), pack.name(d.name), loose.get(&i).map_or(String::new(), u32::to_string))?;
    }
    tsv.flush()?;
    Ok(())
}
