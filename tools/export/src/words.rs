//! The unused declarations as a graph with what holds them as places of its own: every line, every written word in it, every declaration that may work unseen.
//! So "how many lines fall if this one holder goes" is a subtraction. Rules as stage 4 of the sure list (`why/stages.rs`). Two kinds of holding need two things at
//! once (`x.foo` its type, an instance its whole heading): such a place passes on only while all in `also` stays. `Walk` follows that and says what the rules say
//! (`agree` tests it on random sets, `proof/order/Agree.lean`); the numbers of the order leave `also` out, so they may say too few lines, never too many.
use crate::Res;
use crate::order::{NO, Order, Raw, Rows, certified};
use std::collections::{BTreeMap, BinaryHeap, HashMap};
use std::fmt::Write;
use std::path::Path;

pub struct Node { pub file: u32, pub first: u32, pub last: u32, pub want: bool, pub kind: String, pub light: bool, pub proved: bool, pub name: String, pub head: String, pub weak: u8, pub plain: bool }
#[derive(Clone, Copy)] pub struct Edge { pub by: u32, pub to: u32, pub at: u32, pub how: u8, pub more: u8, pub with: u32 }
pub struct World { pub nodes: Vec<Node>, pub files: Vec<String>, pub items: Vec<(u32, u32)>, pub edges: Vec<Edge>, pub start: Vec<u32>, pub truth: std::collections::HashSet<(u32, u32)>, pub index: Vec<bool> }

const FREE: [&str; 18] = ["import", "module", "namespace", "section", "noncomputable", "public", "meta", "end", "open", "variable", "universe", "set_option", "include", "omit", "p2m_open", "p2m_open_scoped", "p2m_reactivate", "p2m_export"];

/// Attributes that show a declaration only to `simp` and the search for instances.
pub fn plain(attributes: &str) -> bool { attributes.split([' ', ',']).filter(|w| !w.is_empty()).all(|w| matches!(w, "simp" | "simps" | "high" | "low" | "local" | "scoped" | "inherit_doc" | "deprecated" | "nolint" | "instance" | "reducible") || w.bytes().all(|c| c.is_ascii_digit())) }

impl World {
    pub fn lines(&self, i: usize) -> u32 { let n = &self.nodes[i]; if n.want { n.last - n.first + 1 } else { 0 } }
    pub fn of(&self, i: usize) -> &[Edge] { &self.edges[self.start[i] as usize..self.start[i + 1] as usize] }
    pub fn line(&self, i: usize) -> bool { self.nodes[i].kind == "context" }

    pub fn read(dump: &Path, list: &str) -> Res<World> {
        let unclear: HashMap<(String, u32), String> = std::fs::read_to_string(list)?.lines().filter_map(|l| { let w: Vec<&str> = l.split('\t').collect(); Some(((w[1].to_string(), w[2].parse().ok()?), w[6].strip_prefix("unclear: ")?.to_string())) }).collect();
        let mut index = vec![]; let (mut nodes, mut files, mut items): (Vec<Node>, Vec<String>, Vec<(u32, u32)>) = Default::default();
        for l in std::fs::read_to_string(dump.join("nodes.tsv"))?.lines() {
            let w: Vec<&str> = l.split('\t').collect(); if files.last().is_none_or(|f| f != w[1]) { files.push(w[1].into()); items.push((nodes.len() as u32, nodes.len() as u32)); } items.last_mut().unwrap().1 += 1;
            let plain = plain(w[13]);
            let unseen: u8 = w.get(15).map_or(Ok(0), |x| x.parse())?; let want = w[5] == "1"; let first: u32 = w[2].parse()?;
            let weak = if !want || w[7] == "context" { 0 } else { match unclear.get(&(w[1].to_string(), first)).map(String::as_str) { None => unseen, Some("example") => 3, Some(s) if s.starts_with("instance") && unseen < 2 || s == "by definition" && plain => 1, _ => 2 } };
            index.push(w[10] == "1"); nodes.push(Node { file: files.len() as u32 - 1, first, last: w[3].parse()?, want, kind: w[7].into(), light: false, proved: w[9] == "1", name: w[11].into(), head: w[12].into(), weak, plain });
        }
        for &(p, q) in &items { let v = &nodes[p as usize..q as usize]; let light = v.iter().any(|x| x.kind != "context") && v.iter().all(|x| if x.kind == "context" { x.head.is_empty() || FREE.contains(&x.head.as_str()) } else { x.kind != "meta" }); nodes[p as usize..q as usize].iter_mut().for_each(|x| x.light = light); }
        let bytes = std::fs::read(dump.join("edges.bin"))?; let mut edges = vec![]; let mut truth = std::collections::HashSet::new();
        for c in bytes.chunks_exact(20) {
            let u = |k: usize| u32::from_le_bytes(c[k..k + 4].try_into().unwrap()); let e = Edge { by: u(0), to: u(4), at: u(8), how: c[12], more: c[15], with: u(16) }; let by = &nodes[e.by as usize]; if e.how == 5 { truth.insert((e.by, e.to)); }
            let counts = e.how != 5 && (e.how == 1 || e.how == 4 || !by.proved || c[14] > 0) && nodes[e.to as usize].want;
            let nothing = by.kind == "context" && matches!(by.head.as_str(), "namespace" | "end" | "import" | "public" | "section" | "set_option") || e.more & 2 != 0 && e.how != 1 && by.kind != "context";
            // What the heading names counts for the heading even if it holds nothing itself.
            if counts && !nothing || e.more & 5 == 5 && nodes[e.to as usize].want && e.how < 3 { edges.push(Edge { how: if counts && !nothing { e.how } else { 0 }, ..e }); }
        }
        edges.sort_unstable_by_key(|e| (e.by, e.at, e.to, e.how)); edges.shrink_to_fit(); let mut start = vec![0u32; nodes.len() + 1]; edges.iter().for_each(|e| start[e.by as usize + 1] += 1); for i in 0..nodes.len() { start[i + 1] += start[i]; }
        Ok(World { nodes, files, items, edges, start, truth, index })
    }

    /// The types an instance names in its heading: it works only while all of them stay.
    pub fn heading(&self, i: usize) -> impl Iterator<Item = usize> + '_ { self.of(i).iter().filter(|e| e.more & 5 == 5 && (e.how < 3) && matches!(self.nodes[e.to as usize].kind.as_str(), "structure" | "inductive" | "class")).map(|e| e.to as usize) }

    /// Who stays, exactly. `free`: edges that hold nothing; `asleep`: declarations that do not work unseen after all.
    pub fn exact(&self, free: &dyn Fn(usize, &Edge) -> bool, asleep: &dyn Fn(usize) -> bool) -> Vec<bool> {
        let n = self.nodes.len(); let (mut stays, mut awake, mut todo, mut later) = (vec![false; n], vec![false; self.files.len()], vec![], vec![]);
        for (f, &(p, q)) in self.items.iter().enumerate() { awake[f] = !self.nodes[p as usize].light; for i in p as usize..q as usize { let x = &self.nodes[i]; if if x.kind == "context" { awake[f] } else { !x.want || x.weak == 2 && !asleep(i) } { stays[i] = true; todo.push(i); } } }
        let ready = |i: usize, stays: &Vec<bool>| self.heading(i).all(|t| stays[t]); let mut waiting: Vec<usize> = (0..n).filter(|&i| self.nodes[i].weak == 1 && !asleep(i)).collect();
        loop {
            while let Some(p) = todo.pop() {
                let f = self.nodes[p].file as usize; if !awake[f] && !self.line(p) { awake[f] = true; for i in self.items[f].0 as usize..self.items[f].1 as usize { if self.line(i) && !stays[i] { stays[i] = true; todo.push(i); } } }
                for (k, e) in self.of(p).iter().enumerate() { let q = e.to as usize; if stays[q] || e.how == 0 || free(self.start[p] as usize + k, e) { continue }
                    if self.condition(e).is_some_and(|w| !stays[w]) || e.how == 4 && self.nodes[q].plain && !ready(q, &stays) { later.push(*e); continue } stays[q] = true; todo.push(q); }
            }
            later.retain(|e: &Edge| { let q = e.to as usize; if stays[q] { return false } let yes = if e.how == 4 { ready(q, &stays) } else { stays[e.with as usize] }; if yes { stays[q] = true; todo.push(q); } !yes });
            waiting.retain(|&i| { if stays[i] { return false } if ready(i, &stays) { stays[i] = true; todo.push(i); return false } true });
            if todo.is_empty() { return stays }
        }
    }
    /// What an edge still waits for: the type of `x.foo`, the types in the heading of what a tactic finds.
    pub fn missing<'a>(&'a self, e: &'a Edge, stays: &'a [bool]) -> impl Iterator<Item = usize> + 'a {
        let q = e.to as usize; let heads = (e.how == 4 && self.nodes[q].plain).then(|| self.heading(q)); self.condition(e).into_iter().chain(heads.into_iter().flatten()).filter(|&t| !stays[t])
    }
    pub fn condition(&self, e: &Edge) -> Option<usize> { (e.how == 3 && e.with < NO - 1 && self.nodes[e.with as usize].want).then_some(e.with as usize) }
    pub fn gone(&self, stays: &[bool]) -> (u32, u32) { (0..self.nodes.len()).filter(|&i| self.nodes[i].want && !stays[i]).fold((0, 0), |s, i| (s.0 + 1, s.1 + self.lines(i))) }
}

/// The nodes behind the declarations: files, then for each line or declaration that holds by words one node, one for each word, one for each that works unseen.
pub struct Holders { pub raw: Raw, pub of_line: HashMap<u32, u32>, pub word: Vec<(u32, u32, u8, Vec<u32>)>, pub first_word: u32, pub unseen: HashMap<u32, u32>,
    /// A place passes on only while these stay; and the other way round.
    pub also: Rows, pub wakes: Rows,
    /// The declaration such a place between word and declaration stands for.
    pub goal: HashMap<u32, u32> }

pub fn graph(w: &World, stays: &[bool]) -> Holders {
    let (n, nf) = (w.nodes.len(), w.files.len()); let mut needs: Vec<Vec<u32>> = vec![vec![]; n + nf]; let mut roots = vec![]; let (mut of_line, mut unseen) = (HashMap::new(), HashMap::new()); let mut words: Vec<(u32, u32, u8, Vec<u32>)> = vec![];
    for (f, &(p, q)) in w.items.iter().enumerate() { let light = w.nodes[p as usize].light; if !light { roots.push((n + f) as u32); } for i in p as usize..q as usize { if !stays[i] { continue } if w.line(i) { needs[n + f].push(i as u32); } else { if light { needs[i].push((n + f) as u32); } if !w.nodes[i].want { roots.push(i as u32); } } } }
    let mut also: HashMap<u32, Vec<u32>> = HashMap::new(); let mut gates: HashMap<(u32, u32), u32> = HashMap::new();
    for i in 0..n { if !stays[i] { continue } let mut mine: Vec<&Edge> = w.of(i).iter().collect(); mine.sort_by_key(|e| (e.at, e.how, e.to));
        for e in mine { let q = e.to as usize; if e.how == 0 || !stays[q] || w.condition(e).is_some_and(|c| !stays[c]) || e.how == 4 && w.nodes[q].plain && !w.heading(q).all(|t| stays[t]) { continue }
            if e.how == 1 { needs[i].push(e.to); continue }
            let with: Vec<u32> = if e.how == 4 { if w.nodes[q].plain { w.heading(q).map(|t| t as u32).collect() } else { vec![] } } else { w.condition(e).map(|c| c as u32).into_iter().collect() };
            let to = if with.is_empty() || e.how == 3 && with[0] == e.to { e.to } else { let key = (e.to, if e.how == 4 { NO } else { with[0] }); *gates.entry(key).or_insert_with(|| { let g = needs.len() as u32; needs.push(vec![e.to]); also.insert(g, with); g }) };
            match words.last_mut() { Some(x) if x.0 == i as u32 && x.1 == e.at && x.2 == e.how => x.3.push(to), _ => words.push((i as u32, e.at, e.how, vec![to])) } } }
    for x in &words { if !of_line.contains_key(&x.0) { let h = needs.len() as u32; needs.push(vec![]); needs[x.0 as usize].push(h); of_line.insert(x.0, h); } }
    for i in 0..n { if stays[i] && (w.nodes[i].weak == 2 || w.nodes[i].weak == 1 && w.heading(i).all(|t| stays[t])) { let h = needs.len() as u32; needs.push(vec![i as u32]); unseen.insert(i as u32, h); match w.heading(i).next() { Some(t) if w.nodes[i].weak != 2 => { also.insert(h, w.heading(i).map(|t| t as u32).collect()); needs[t].push(h) } _ => roots.push(h) } } }
    let first_word = needs.len() as u32; for (k, x) in words.iter_mut().enumerate() { x.3.dedup(); needs[of_line[&x.0] as usize].push(first_word + k as u32); needs.push(x.3.clone()); }
    // What is there without any word (used declarations, lines of their files) does not need to be needed: edges from elsewhere to it would only make circles,
    // and a circle falls as a whole in the order (31 Dec: a word in a line was one place with the file and all its lines).
    { let mut there = vec![false; needs.len()]; let own: std::collections::HashSet<u32> = unseen.values().copied().collect(); let mut todo: Vec<u32> = roots.iter().copied().filter(|r| !own.contains(r)).collect(); todo.iter().for_each(|&r| there[r as usize] = true);
        while let Some(x) = todo.pop() { for &y in &needs[x as usize] { if y < first_word && !own.contains(&y) && !there[y as usize] { there[y as usize] = true; todo.push(y); } } }
        for x in 0..needs.len() { if !there[x] { needs[x].retain(|&y| !there[y as usize]); } } }
    let also = Rows::new((0..needs.len() as u32).map(|x| also.remove(&x).unwrap_or_default())); let wakes = also.turned(needs.len());
    needs.iter_mut().for_each(|v| { v.sort_unstable(); v.dedup(); }); let weight = (0..needs.len()).map(|i| if i < n { w.lines(i) } else { 0 }).collect(); roots.sort_unstable(); roots.dedup();
    let names = (0..n).map(|i| if w.nodes[i].name.is_empty() { format!("{}:{}", w.files[w.nodes[i].file as usize], w.nodes[i].first) } else { w.nodes[i].name.split(' ').next().unwrap().to_string() }).chain((n..needs.len()).map(|_| String::new())).collect();
    Holders { raw: Raw { needs: Rows::new(needs.into_iter()), roots, weight, names }, of_line, word: words, first_word, unseen, also, wakes, goal: gates.into_iter().map(|(k, g)| (g, k.0)).collect() }
}

impl Holders { fn target(&self, t: u32) -> u32 { self.goal.get(&t).copied().unwrap_or(t) } }
/// Who stays, by the graph with its circles and with `also`: what the rules say.
#[derive(Clone)] pub struct Walk { pub stays: Vec<bool> }
impl Walk {
    pub fn new(h: &Holders) -> Walk { Walk { stays: vec![false; h.raw.weight.len()] } }
    fn open(&mut self, h: &Holders, stop: &[bool], x: u32, new: &mut Vec<u32>) {
        for &g in std::iter::once(&x).chain(h.wakes.of(x)) { if !self.stays[g as usize] || h.also.of(g).iter().any(|&c| !self.stays[c as usize]) { continue }
            for &y in h.raw.needs.of(g) { if !self.stays[y as usize] && !stop[y as usize] { self.stays[y as usize] = true; new.push(y); } } }
    }
    /// Puts in what `from` reaches, not through `stop`; its lines. More than `most`: changes nothing.
    pub fn add(&mut self, h: &Holders, stop: &[bool], from: &[u32], most: u32) -> Option<u32> {
        let (mut new, mut lines, mut k) = (vec![], 0, 0); for &x in from { if !self.stays[x as usize] { self.stays[x as usize] = true; new.push(x); } }
        while k < new.len() { let x = new[k]; k += 1; lines += h.raw.weight[x as usize]; if lines > most { new.iter().for_each(|&x| self.stays[x as usize] = false); return None }
            self.open(h, stop, x, &mut new); }
        Some(lines)
    }
    /// The lines `x` would add; changes nothing.
    fn alone(&mut self, h: &Holders, stop: &[bool], x: u32) -> u32 { let mut lines = 0; let (mut new, mut k) = (vec![x], 0); self.stays[x as usize] = true;
        while k < new.len() { let x = new[k]; k += 1; lines += h.raw.weight[x as usize]; self.open(h, stop, x, &mut new); } new.iter().for_each(|&x| self.stays[x as usize] = false); lines }
    pub fn without(h: &Holders, gone: &[bool]) -> Walk { let mut w = Walk::new(h); let r: Vec<u32> = h.raw.roots.iter().copied().filter(|&r| !gone[r as usize]).collect(); w.add(h, gone, &r, NO); w }
}
/// The rules' own answer when these places (words, or declarations at work unseen) hold nothing.
fn by_rules(w: &World, h: &Holders, gone: &[u32]) -> Vec<bool> {
    let mut free = vec![false; w.edges.len()]; let mut asleep = vec![false; w.nodes.len()]; let own: HashMap<u32, u32> = h.unseen.iter().map(|(&i, &p)| (p, i)).collect();
    for &g in gone { if g >= h.first_word { let x = &h.word[(g - h.first_word) as usize]; for k in w.start[x.0 as usize]..w.start[x.0 as usize + 1] { let e = &w.edges[k as usize]; if e.at == x.1 && e.how == x.2 { free[k as usize] = true; } } } else { asleep[own[&g] as usize] = true; } }
    w.exact(&|k, _| free[k], &|i| asleep[i])
}
/// Declarations at which graph and rules differ, for these places gone.
fn differ(w: &World, h: &Holders, gone: &[u32]) -> usize { let mut stop = vec![false; h.raw.weight.len()]; gone.iter().for_each(|&g| stop[g as usize] = true); let (a, b) = (Walk::without(h, &stop), by_rules(w, h, gone)); (0..w.nodes.len()).filter(|&i| w.nodes[i].want && a.stays[i] != b[i]).count() }
/// The check: random sets of holders of all sizes (one to all, evenly by the logarithm), half of them starts only; graph = rules for each declaration, and the
/// order's number never above the rules'. AGREE=number of sets, SEED=other sets.
fn agree(w: &World, h: &Holders, o: &mut Order, stays: &[bool], sets: u32) -> Res {
    let t = std::time::Instant::now(); let mut r = 0x9e3779b97f4a7c15u64 ^ std::env::var("SEED").map_or(Ok(0), |x| x.parse::<u64>())?; let mut next = move || { r ^= r << 13; r ^= r >> 7; r ^= r << 17; r };
    let all: Vec<u32> = (h.first_word..h.first_word + h.word.len() as u32).chain(h.unseen.values().copied()).collect(); let starts: Vec<u32> = all.iter().copied().filter(|&p| if p >= h.first_word { let b = &w.nodes[h.word[(p - h.first_word) as usize].0 as usize]; !b.want } else { h.raw.roots.binary_search(&p).is_ok() }).collect();
    let mut size: HashMap<u32, u32> = HashMap::new(); o.place.iter().filter(|&&p| p != NO).for_each(|&p| *size.entry(p).or_default() += 1); let base = w.gone(stays).1; let alone = crate::order::alone(&h.raw); let (mut one, mut one_over) = (0, 0); let (mut bad, mut over, mut under, mut circle, mut some, mut lines) = (0, 0, 0, 0, 0, 0u64);
    let mut top = all.clone(); top.sort_unstable_by_key(|&p| std::cmp::Reverse(alone[p as usize])); let mut worst = 0; for &p in top[..60].iter().chain(top[60..].iter().step_by(top.len() / 60)) { let x = w.gone(&by_rules(w, h, &[p])).1 - base; one += 1; one_over += (alone[p as usize] > x) as u32; worst = worst.max(x - x.min(alone[p as usize])); } println!("{one} single holders: `alone` above the rules in {one_over}, below by at most {worst} lines");
    for k in 0..sets { let from = if k % 2 == 0 { &starts } else { &all }; let many = (from.len() as f64).powf((k / 2) as f64 / (sets / 2).max(2) as f64).round() as usize; let gone: Vec<u32> = (0..many).map(|_| from[(next() % from.len() as u64) as usize]).collect();
        let mut stop = vec![false; h.raw.weight.len()]; gone.iter().for_each(|&g| stop[g as usize] = true); let (a, b) = (Walk::without(h, &stop), by_rules(w, h, &gone)); let d = (0..w.nodes.len()).filter(|&i| w.nodes[i].want && a.stays[i] != b[i]).count(); bad += (d > 0) as u32; if d > 0 { println!("set {k} of {many}: graph and rules differ at {d} declarations"); }
        let exact = w.gone(&b).1 - base; if many == 1 { one += 1; let x = alone[gone[0] as usize]; one_over += (x > exact) as u32; } lines += exact as u64; some += (exact > 0) as u32; let in_circle = gone.iter().any(|&g| size.get(&o.place[g as usize]).is_some_and(|&s| s > 1)); let l = o.out(&gone.iter().map(|&g| o.place[g as usize]).filter(|&p| p != NO).collect::<Vec<_>>()); o.undo(); circle += in_circle as u32; over += (!in_circle && l > exact) as u32; under += (!in_circle && l < exact) as u32; }
    println!("[{:.1} s] {sets} random sets of 1 to {} holders ({some} free lines, {lines} in all): graph and rules differ in {bad}; the order's number above the rules' in {over}, below in {under} (not asked for {circle} sets with a place in a circle); of {one} single holders `alone` is above the rules in {one_over}", t.elapsed().as_secs_f32(), all.len());
    if bad + over + one_over > 0 { Err(format!("graph and rules differ in {bad} sets; numbers of the order above the rules: {}", over + one_over).into()) } else { Ok(()) }
}

pub fn order_words(dump: &str, list: &str, work: &Path, questions: &[&str]) -> Res {
    let t = std::time::Instant::now(); let w = World::read(Path::new(dump), list)?; println!("[{:.1} s] read: {} places of the text, {} edges", t.elapsed().as_secs_f32(), w.nodes.len(), w.edges.len());
    let stays = w.exact(&|_, _| false, &|_| false); println!("[{:.1} s] goes without any holder: {:?}; unused in all: {:?}", t.elapsed().as_secs_f32(), w.gone(&stays), w.gone(&vec![false; stays.len()]));
    let h = graph(&w, &stays); let mut o = certified(&h.raw, work)?; let total = *o.sum.last().unwrap();
    let missed = (0..w.nodes.len()).filter(|&i| w.nodes[i].want && stays[i] != (o.place[i] != NO)).count(); if missed > 0 { return Err(format!("the graph and the exact answer differ at {missed} declarations").into()) }
    println!("[{:.1} s] held: {total} lines; words that hold {}, lines and declarations with such words {}, work unseen {}", t.elapsed().as_secs_f32(), h.word.len(), h.of_line.len(), h.unseen.len());
    if differ(&w, &h, &[]) > 0 { return Err("the graph and the rules differ with nothing gone".into()) } if let Ok(k) = std::env::var("AGREE") { return agree(&w, &h, &mut o, &stays, k.parse()?) }
    if let Ok(text) = std::env::var("BOUND") { return bound(&w, &stays, &text) }
    // FREE=table with FILE:LINE, kind and name, and `@byte name|x.foo|tactic` (a word; without the way: each way) or `unseen ..`: these hold nothing; what falls then, by the rules. A row that names nothing is an error.
    if let Ok(list) = std::env::var("FREE") { let text = std::fs::read_to_string(list)?; let key = |i: u32| { let x = &w.nodes[i as usize]; (format!("{}:{}", w.files[x.file as usize], x.first), x.name.split(' ').next().unwrap_or("").to_string()) }; let mut at: HashMap<(String, String), Vec<u32>> = HashMap::new(); for (k, x) in h.word.iter().enumerate() { at.entry(key(x.0)).or_default().push(h.first_word + k as u32); } for (&i, &p) in &h.unseen { at.entry(key(i)).or_default().push(p); }
        let mut gone = vec![]; for l in text.lines() { let c: Vec<&str> = l.split('\t').collect(); let word: Option<u32> = c[2].strip_prefix('@').and_then(|d| d.split(' ').next()?.parse().ok()); let way = c[2].split(' ').nth(1); if word.is_none() && !c[2].starts_with("unseen") { return Err(format!("FREE: neither a word nor `unseen`: {l}").into()) } let before = gone.len();
            for &p in at.get(&(c[0].to_string(), c[1].rsplit(' ').next().unwrap().to_string())).into_iter().flatten() { if match word { Some(b) => p >= h.first_word && { let x = &h.word[(p - h.first_word) as usize]; x.1 == b && way.is_none_or(|t| t == how(x.2)) }, None => p < h.first_word } { gone.push(p); } } if gone.len() == before { return Err(format!("FREE: no such holder: {l}").into()) } }
        let (a, b) = (w.gone(&stays), w.gone(&by_rules(&w, &h, &gone))); println!("by the rules, with {} rows of FREE: {:?} more", text.lines().count(), (b.0 - a.0, b.1 - a.1)); return Ok(()) }
    if !questions.is_empty() { return crate::order::ask(&mut o, &h.raw, questions) }
    starts(&w, &h, &o, work)?; if std::env::var("STARTS").is_ok() { return Ok(()) }
    tables(&w, &h, &mut o, &stays, work)?; println!("[{:.1} s] tables", t.elapsed().as_secs_f32()); Ok(())
}

/// Every single holder, every line, every file, every spelling, every unused declaration, by the lines that fall with it alone; then greedily.
fn tables(w: &World, h: &Holders, o: &mut Order, _stays: &[bool], work: &Path) -> Res {
    let last = |to: u32| w.nodes[to as usize].name.split(' ').next().unwrap_or("").rsplit('.').next().unwrap_or("").to_string();
    let place = |i: u32| { let x = &w.nodes[i as usize]; format!("{}:{}\t{} {}", w.files[x.file as usize], x.first, if x.kind == "context" { x.head.as_str() } else if x.want { "unused" } else { "used" }, x.name.split(' ').next().unwrap_or("")) };
    let mut sets: Vec<(char, String, Vec<u32>)> = vec![]; let (mut files, mut spell): (BTreeMap<u32, Vec<u32>>, BTreeMap<(u8, String), Vec<u32>>) = Default::default();
    for (&i, &p) in &h.of_line { sets.push(('l', place(i), vec![p])); files.entry(w.nodes[i as usize].file).or_default().push(p); }
    for (&i, &p) in &h.unseen { sets.push(('u', place(i), vec![p])); files.entry(w.nodes[i as usize].file).or_default().push(p); }
    for (k, x) in h.word.iter().enumerate() { let p = h.first_word + k as u32; sets.push(('w', format!("{}\t@{} {} {}", place(x.0), x.1, how(x.2), last(h.target(x.3[0]))), vec![p])); spell.entry((x.2, last(h.target(x.3[0])))).or_default().push(p); }
    for (f, v) in files { sets.push(('f', w.files[f as usize].clone(), v)); } for ((k, s), v) in spell { sets.push(('s', format!("{} {s}\t{} words", how(k), v.len()), v)); }
    for i in 0..w.nodes.len() { if w.nodes[i].want && o.place[i] != NO { sets.push(('d', place(i as u32), vec![i as u32])); } }
    let mut size: HashMap<u32, u32> = HashMap::new(); o.place.iter().filter(|&&p| p != NO).for_each(|&p| *size.entry(p).or_default() += 1);
    // A circle goes as a whole in the order: what stands in one has only its own number (`alone`), and is left out of the sets and the greedy search.
    let alone = crate::order::alone(&h.raw); let whole: Vec<bool> = sets.iter().map(|s| s.2.iter().any(|&p| size.get(&o.place[p as usize]).is_some_and(|&n| n > 1))).collect(); println!("single holders in a circle {}, sets with a place in a circle, left out: {}", (0..sets.len()).filter(|&k| whole[k] && sets[k].2.len() == 1).count(), (0..sets.len()).filter(|&k| whole[k] && sets[k].2.len() > 1).count());
    let places: Vec<Vec<u32>> = sets.iter().map(|s| s.2.iter().map(|&p| o.place[p as usize]).filter(|&p| p != NO).collect()).collect();
    let mut out = String::new(); let mut rows: Vec<(u32, usize)> = (0..sets.len()).map(|k| (if sets[k].2.len() == 1 { alone[sets[k].2[0] as usize] } else if whole[k] { 0 } else { let l = o.out(&places[k]); o.undo(); l }, k)).filter(|r| r.0 > 0).collect(); rows.sort_unstable_by_key(|r| (std::cmp::Reverse(r.0), r.1));
    for (l, k) in &rows { writeln!(out, "{}\t{l}\t{}", sets[*k].0, sets[*k].1)?; } std::fs::write(work.join("single.tsv"), out)?;
    // Greedy for each kind: the best next holder, those before it gone.
    for kind in ['w', 'l', 'f', 's', 'd'] {
        let mut heap: BinaryHeap<(u32, usize)> = rows.iter().filter(|r| !whole[r.1]).filter(|r| sets[r.1].0 == kind || kind == 'l' && sets[r.1].0 == 'u').copied().collect(); let (mut sum, mut text, mut k) = (0, String::new(), 0);
        // What a holder frees grows when others are gone, so the 300 best are asked again each time.
        while k < 400 {
            let mut some: Vec<(u32, usize)> = (0..300).filter_map(|_| heap.pop()).map(|(_, s)| { let (m, f) = (o.log.len(), o.fallen.len()); let l = o.out(&places[s]); o.back(m, f); (l, s) }).filter(|x| x.0 > 0).collect(); some.sort_unstable();
            let Some((l, s)) = some.pop() else { if heap.is_empty() { break } continue }; heap.extend(some); o.out(&places[s]); sum += l; k += 1; writeln!(text, "{k}\t{l}\t{sum}\t{}", sets[s].1)?;
        }
        o.undo(); std::fs::write(work.join(format!("greedy-{kind}.tsv")), text)?; println!("greedy {kind}: {k} holders, {sum} lines");
    }
    Ok(())
}

fn how(k: u8) -> &'static str { match k { 2 => "name", 3 => "x.foo", _ => "tactic" } }

/// Every chain begins at a word in a line or declaration that stays by itself, or at a declaration that may work unseen. Only these must be judged: what stands
/// between unused declarations falls with them. starts.tsv: class, lines this one alone would hold with all other starts gone, place, word. Then the fewest found.
fn starts(w: &World, h: &Holders, o: &Order, work: &Path) -> Res {
    let used_file: Vec<bool> = w.items.iter().map(|&(p, q)| !w.nodes[p as usize].light || (p..q).any(|i| !w.nodes[i as usize].want && w.nodes[i as usize].kind != "context")).collect();
    let mut all: Vec<(u32, &str, u32, String)> = vec![]; // place in the graph, class, file, text
    for (k, x) in h.word.iter().enumerate() { let b = &w.nodes[x.0 as usize]; if b.want || b.kind == "context" && !used_file[b.file as usize] { continue }
        let class = match (x.2, b.kind.as_str(), b.head.as_str(), b.proved) { (3, "context", ..) => "2 x.foo in a line", (3, "meta", ..) => "3 x.foo in a notation", (3, _, _, true) => "1 x.foo, the term lacks it", (3, ..) => "3 x.foo, text changed", (2, "context", "variable", _) => "7 name in a variable line", (2, "context", ..) => "6 name in another line", (2, "meta", ..) => "8 name in a notation", (2, _, _, true) => "4 name, the term lacks it", (2, ..) => "8 name, text changed", _ => "5 a tactic could find it" };
        let t: Vec<&str> = x.3.iter().take(2).map(|&t| w.nodes[h.target(t) as usize].name.split(' ').next().unwrap()).collect(); all.push((h.first_word + k as u32, class, b.file, format!("{}:{}\t{} {}\t@{} {}\t{}", w.files[b.file as usize], b.first, b.head, b.name.split(' ').next().unwrap(), x.1, how(x.2), t.join(" ")))); }
    for (&i, &p) in &h.unseen { let b = &w.nodes[i as usize]; if b.weak == 2 || w.heading(i as usize).next().is_none() { all.push((p, if b.weak == 1 { "9 instance without a type of ours" } else { "9 may work unseen" }, b.file, format!("{}:{}\t{} {}\tunseen {}\t", w.files[b.file as usize], b.first, b.kind, b.name.split(' ').next().unwrap(), b.head))); } }
    all.sort_by_key(|x| x.0); let mut stop = vec![false; h.raw.weight.len()]; all.iter().for_each(|x| stop[x.0 as usize] = true); let total = *o.sum.last().unwrap();
    let base = Walk::without(h, &stop); let sure: u32 = (0..w.nodes.len()).filter(|&i| base.stays[i]).map(|i| w.lines(i)).sum();
    println!("starts {}; with all of them gone still held (Lean's index says so): {sure} lines; at most {} fall", all.len(), total - sure);
    let mut classes: Vec<&str> = all.iter().map(|x| x.1).collect(); classes.sort_unstable(); classes.dedup();
    for c in &classes { let on = |f: &dyn Fn(&str) -> bool| { let mut seen = base.clone(); let from: Vec<u32> = all.iter().filter(|x| f(x.1)).map(|x| x.0).collect(); total - sure - seen.add(h, &stop, &from, NO).unwrap() }; println!("{c}\tstarts {}\talone gone {}\tgone with those above {}\tthis class alone holds {}", all.iter().filter(|x| x.1 == *c).count(), on(&|x| x != *c), on(&|x| x > *c), total - sure - on(&|x| x == *c)); }
    let mut out: Vec<(u32, usize)> = vec![]; let mut seen = base.clone(); for (k, x) in all.iter().enumerate() { let l = seen.alone(h, &stop, x.0); out.push((l, k)); }
    out.sort_unstable_by_key(|x| (std::cmp::Reverse(x.0), x.1)); std::fs::write(work.join("starts.tsv"), out.iter().map(|&(l, k)| format!("{}\t{l}\t{}\n", all[k].1, all[k].3)).collect::<String>())?;
    // The fewest to judge: begin with all gone, put back the cheapest first.
    let mut files: BTreeMap<u32, Vec<u32>> = BTreeMap::new(); all.iter().for_each(|x| files.entry(x.2).or_default().push(x.0));
    for (what, sets) in [("words", all.iter().map(|x| (x.3.clone(), vec![x.0])).collect::<Vec<_>>()), ("files", files.into_iter().map(|(f, v)| (w.files[f as usize].clone(), v)).collect())] {
        let mut seen = base.clone(); let mut rest: Vec<usize> = (0..sets.len()).collect(); let (mut kept, mut most) = (sure, 0); let mut marks = vec![10, 20, 30, 50, 80, 90]; println!("{what}: {} in all", sets.len());
        while !rest.is_empty() && !marks.is_empty() { let mut next = vec![]; for (i, &k) in rest.iter().enumerate() { if marks.is_empty() { break } match seen.add(h, &stop, &sets[k].1, most) { Some(l) => { kept += l; while marks.last().is_some_and(|&m| kept as u64 * 100 > total as u64 * (100 - m) as u64) { let m = marks.pop().unwrap(); let left: Vec<usize> = next.iter().copied().chain(rest[i..].iter().copied()).collect(); println!("  {m}% of the held lines fall when {} are gone: {} lines", left.len(), total - (kept - l)); let gone: Vec<u32> = left.iter().flat_map(|&k| sets[k].1.iter().copied()).collect(); let d = differ(w, h, &gone); if d > 0 { return Err(format!("graph and rules differ at {d} declarations").into()) } println!("      the rules say the same: {} lines", w.gone(&by_rules(w, h, &gone)).1 + total - w.gone(&vec![false; w.nodes.len()]).1); std::fs::write(work.join(format!("fewest-{what}-{m}.tsv")), left.iter().map(|&k| sets[k].0.clone() + "\n").collect::<String>())?; } } None => next.push(k) } } rest = next; most = most * 3 / 2 + 1; }
    }
    Ok(())
}

/// Rule 10: the word at `at` was bound before in the same declaration, by `fun`, `intro`, `obtain` and the like. Not for `T.x`: `T` may stand in the type of a binder (11 wrong of 1,353). BOUND=folder with the text.
fn bound_before(text: &str, from: usize, at: usize) -> bool {
    let id = |c: char| c.is_alphanumeric() || matches!(c, '_' | '\'' | '.' | '!' | '?') || ('\u{2080}'..='\u{209c}').contains(&c); let Some(rest) = text.get(at..) else { return false }; let word = &rest[..rest.find(|c| !id(c)).unwrap_or(rest.len())]; if word.is_empty() || word.contains('.') || text[..at].ends_with('.') { return false } let Some(before) = text.get(from..at) else { return false };
    before.match_indices(word).any(|(i, _)| { if before[i + word.len()..].starts_with(id) || before[..i].ends_with(id) { return false } let cut = ["=>", ":=", ";", "\u{21a6}", "<;>", " by ", " from ", "\u{00b7}"].iter().filter_map(|d| before[..i].rfind(d).map(|k| k + d.len())).max().unwrap_or(0); let part = &before[cut..i]; let part = &part[part.rfind('\n').filter(|_| !part.contains("fun ")).unwrap_or(0)..];
        !part.contains(" at ") && part.split(|c: char| !id(c)).any(|w| matches!(w, "fun" | "intro" | "rintro" | "obtain" | "intros")) })
}
/// How often the index says a word in what stays means the declaration, by class, with and without rule 10; and what falls when classes hold nothing.
fn bound(w: &World, stays: &[bool], folder: &str) -> Res {
    let mut texts: HashMap<u32, String> = HashMap::new(); let mut rule = vec![false; w.edges.len()]; let mut count: BTreeMap<(u8, bool, bool), [u32; 2]> = BTreeMap::new();
    for i in 0..w.nodes.len() { let b = &w.nodes[i]; if b.want || b.kind == "context" { continue } for k in w.start[i] as usize..w.start[i + 1] as usize { let e = w.edges[k]; if !matches!(e.how, 2 | 3) { continue }
        let t = texts.entry(b.file).or_insert_with(|| std::fs::read_to_string(format!("{folder}/{}", w.files[b.file as usize])).unwrap_or_default()); let from: usize = t.split_inclusive('\n').take(b.first as usize - 1).map(str::len).sum(); rule[k] = bound_before(t, from, e.at as usize);
        if w.index[i] && !w.truth.is_empty() { count.entry((e.how, b.proved, rule[k])).or_default()[w.truth.contains(&(e.by, e.to)) as usize] += 1; if rule[k] && e.how == 2 && w.truth.contains(&(e.by, e.to)) && std::env::var("SHOW").is_ok() { println!("WRONG\t{}:{}\t{}", w.files[b.file as usize], b.first, t.get(e.at as usize - 40..e.at as usize + 25).unwrap_or("").replace('\n', " | ")); } } } if texts.len() > 200 { texts.clear(); } }
    for ((how, proved, ten), [no, yes]) in count { println!("how {how}, term known {proved}, rule 10 {ten}: index says it means it {yes} of {}", no + yes); }
    let base = w.gone(stays); let say = |what: &str, f: &dyn Fn(usize, &Edge) -> bool| { let g = w.gone(&w.exact(f, &|_| false)); println!("{what}: {} declarations, {} lines more", g.0 - base.0, g.1 - base.1); };
    let used = |e: &Edge| w.nodes[e.by as usize].proved && w.nodes[e.by as usize].kind != "context"; say("rule 10, term known", &|k, e| rule[k] && used(e)); say("rule 10, all", &|k, _| rule[k]); say("rule 10 and x.foo with a known term", &|k, e| rule[k] && used(e) || e.how == 3 && used(e)); say("all words with a known term", &|_, e| matches!(e.how, 2 | 3) && used(e)); Ok(())
}
