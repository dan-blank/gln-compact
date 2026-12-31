//! One order for a graph of needs. Every place gets a number, and the number means three things: who needs stands before what it needs; what falls when X goes
//! is the stretch [X, X + size); its lines are the difference of two running sums. The table is judged by the proved checker (`proof/order/`): without its yes no answer.
//! `terms`: the declarations gln's main theorems need, by the export. `words`: the unused declarations and the written words that hold them (`hold`, DUMP=).
use crate::Res;
use std::collections::HashMap;
use std::path::Path;
pub const NO: u32 = u32::MAX;

/// Rows of numbers one after the other.
pub struct Rows { ends: Vec<u32>, all: Vec<u32> }
impl Rows {
    pub fn of(&self, i: u32) -> &[u32] { let i = i as usize; &self.all[if i == 0 { 0 } else { self.ends[i - 1] as usize }..self.ends[i] as usize] }
    pub fn new(rows: impl Iterator<Item = Vec<u32>>) -> Rows { let mut r = Rows { ends: vec![], all: vec![] }; for v in rows { r.all.extend(v); r.ends.push(r.all.len() as u32); } r }
    pub fn turned(&self, n: usize) -> Rows {
        let mut ends = vec![0u32; n]; self.all.iter().for_each(|&x| ends[x as usize] += 1);
        let mut at: Vec<u32> = Vec::with_capacity(n); let mut s = 0; for e in ends.iter_mut() { at.push(s); s += *e; *e = s; }
        let mut all = vec![0; self.all.len()];
        for i in 0..self.ends.len() as u32 { for &x in self.of(i) { all[at[x as usize] as usize] = i; at[x as usize] += 1; } }
        Rows { ends, all }
    }
    pub fn bytes(&self) -> usize { 4 * (self.ends.len() + self.all.len()) }
}

pub struct Order {
    pub size: Vec<u32>,     // length of the stretch that falls with this place
    pub sum: Vec<u32>,      // running sum of code lines; sum[i] = lines before i
    pub needs: Rows,
    count: Vec<u32>,    // how many places need this one (0 for what the main theorems are: held from outside)
    pub item: Vec<u32>,     // place -> declaration * 2 + (1 if proof)
    pub place: Vec<u32>,    // the other way round
    pub log: Vec<u32>,      // places whose count went down by one, for undo
    pub fallen: Vec<u32>,
    to: Vec<u32>,       // merged into (itself if not)
    merged: Vec<(u32, u32, u32)>,
}
impl Order {
    pub fn lines(&self, from: u32, to: u32) -> u32 { self.sum[to as usize] - self.sum[from as usize] }
    /// Alone: no walk at all.
    pub fn alone(&self, x: u32) -> u32 { self.lines(x, x + self.size[x as usize]) }
    pub fn holds(&self, x: u32, y: u32) -> bool { x <= y && y < x + self.size[x as usize] }
    /// Takes the places out together with all that falls; returns the lines. `undo` puts back all since `mark`.
    pub fn out(&mut self, xs: &[u32]) -> u32 {
        let mut lines = 0; let mut stack: Vec<u32> = xs.iter().copied().filter(|&x| self.count[x as usize] != NO).collect(); stack.sort_unstable(); stack.dedup();
        for &x in &stack { self.log.push(self.count[x as usize]); self.log.push(x); self.log.push(NO); self.count[x as usize] = NO; }
        while let Some(x) = stack.pop() {
            lines += self.lines(x, x + 1); self.fallen.push(x);
            let (a, b) = (if x == 0 { 0 } else { self.needs.ends[x as usize - 1] as usize }, self.needs.ends[x as usize] as usize);
            for k in a..b {
                let mut y = self.needs.all[k] as usize; while self.to[y] as usize != y { y = self.to[y] as usize; }
                if self.count[y] == NO { continue }
                self.count[y] -= 1; self.log.push(y as u32);
                if self.count[y] == 0 { self.count[y] = NO; self.log.push(0); self.log.push(y as u32); self.log.push(NO); stack.push(y as u32); }
            }
        }
        lines
    }
    pub fn undo(&mut self) { self.back(0, 0); while let Some((x, y, c)) = self.merged.pop() { self.to[x as usize] = x; self.count[y as usize] -= c; } }
    /// Puts back what went since the log and the list of the fallen had these lengths.
    pub fn back(&mut self, log: usize, fallen: usize) {
        while self.log.len() > log { let w = self.log.pop().unwrap();
            if w == NO { let y = self.log.pop().unwrap(); let c = self.log.pop().unwrap(); self.count[y as usize] = c; } else { self.count[w as usize] += 1; }
        }
        self.fallen.truncate(fallen);
    }
    /// Does `y` rest on `x`? The numbers answer most of it: what stands after `x` cannot; what holds `x` alone does; else a walk between the two numbers.
    pub fn rests(&self, y: u32, x: u32, seen: &mut [u32], turn: u32, walks: &mut usize) -> bool {
        if y > x { return false } if self.holds(y, x) { return true } *walks += 1;
        let mut s = vec![y]; while let Some(z) = s.pop() { for &w in self.needs.of(z) { if w == x || w < x && self.holds(w, x) { return true } if w < x && seen[w as usize] != turn { seen[w as usize] = turn; s.push(w); } } } false
    }
    /// `x` and all that it needs, at any distance: what comes back with it. All of it stands behind `x`.
    pub fn with(&self, x: u32, seen: &mut [u32], turn: u32) -> Vec<u32> {
        let (mut v, mut k) = (vec![x], 0); seen[x as usize] = turn; while k < v.len() { for &y in self.needs.of(v[k]) { if seen[y as usize] != turn { seen[y as usize] = turn; v.push(y); } } k += 1; } v
    }
    /// All who need `x` need `y` from now on: one entry, whoever they are. The caller has asked `rests`. Then `out(&[x])`.
    pub fn point(&mut self, x: u32, y: u32) { let c = self.count[x as usize]; self.to[x as usize] = y; self.count[y as usize] += c; self.merged.push((x, y, c)); }
}


/// A graph as it is, circles and all. `weight`: lines; `roots`: held from outside.
pub struct Raw { pub needs: Rows, pub roots: Vec<u32>, pub weight: Vec<u32>, pub names: Vec<String> }

/// Circles to one place, order, stretches, sums, counts. `place` of a node nobody needs is NO.
pub fn build(raw: &Raw) -> (Order, Vec<u32>) {
    let (needs, roots) = (&raw.needs, raw.roots.clone()); let m = needs.ends.len();
    // Tarjan: declarations in a circle become one place.
    let (mut low, mut num, mut on, mut st, mut rep, mut t2) = (vec![0u32; m], vec![0u32; m], vec![false; m], vec![], (0..m as u32).collect::<Vec<u32>>(), 0u32); let mut circles = 0; let mut biggest = 0;
    for &r in &roots { if num[r as usize] != 0 { continue } let mut stack = vec![(r, 0usize)]; t2 += 1; num[r as usize] = t2; low[r as usize] = t2; on[r as usize] = true; st.push(r);
        while let Some(top) = stack.last_mut() { let x = top.0; if let Some(&y) = needs.of(x).get(top.1) { top.1 += 1; let y = y as usize; if num[y] == 0 { t2 += 1; num[y] = t2; low[y] = t2; on[y] = true; st.push(y as u32); stack.push((y as u32, 0)); } else if on[y] { low[x as usize] = low[x as usize].min(num[y]); } }
            else { stack.pop(); if let Some(p) = stack.last() { low[p.0 as usize] = low[p.0 as usize].min(low[x as usize]); } if low[x as usize] == num[x as usize] { let mut k = 0; loop { let y = st.pop().unwrap(); on[y as usize] = false; rep[y as usize] = x; k += 1; if y == x { break } } if k > 1 { circles += k; biggest = biggest.max(k); } } } } }
    let needs = { let mut v: Vec<Vec<u32>> = vec![vec![]; m]; for x in 0..m as u32 { if num[x as usize] == 0 { continue } let r = rep[x as usize]; v[r as usize].extend(needs.of(x).iter().map(|&y| rep[y as usize]).filter(|&y| y != r)); } for w in v.iter_mut() { w.sort_unstable(); w.dedup(); } Rows::new(v.into_iter()) };
    let roots: Vec<u32> = { let mut v: Vec<u32> = roots.iter().map(|&r| rep[r as usize]).collect(); v.sort_unstable(); v.dedup(); v };
    let mut weight = vec![0u32; m]; for x in 0..m { if num[x] != 0 { weight[rep[x] as usize] += raw.weight[x]; } }
    let (mut rank, mut by_rank) = (vec![NO; m], vec![]); let cut: Vec<(u32, u32)> = vec![];
    for &r in &roots { if rank[r as usize] != NO { continue } let mut stack = vec![(r, 0usize)]; rank[r as usize] = NO - 1;
        while let Some(top) = stack.last_mut() { let x = top.0; if let Some(&y) = needs.of(x).get(top.1) { top.1 += 1; if rank[y as usize] == NO { rank[y as usize] = NO - 1; stack.push((y, 0)); } } else { rank[x as usize] = by_rank.len() as u32; by_rank.push(x); stack.pop(); } } }
    let live = by_rank.len(); let _ = (circles, biggest);
    // 4. Dominators, by rank; live+0 is the outside.
    let top = live as u32; let mut up = vec![NO; live + 1]; for &r in &roots { up[rank[r as usize] as usize] = top; }
    for i in (0..top).rev() { for &y in needs.of(by_rank[i as usize]) { if cut.binary_search(&(by_rank[i as usize], y)).is_ok() { continue } let c = rank[y as usize] as usize; if up[c] == NO { up[c] = i; continue } let (mut a, mut b) = (up[c], i); while a != b { if a < b { a = up[a as usize] } else { b = up[b as usize] } } up[c] = a; } }
    // 5. The order: down the tree, children by falling rank.
    let mut size = vec![1u32; live + 1]; for i in 0..live { size[up[i] as usize] += size[i]; }
    let mut place = vec![0u32; live + 1]; let mut next = vec![0u32; live + 1]; next[live] = 0;
    for i in (0..live).rev() { let u = up[i] as usize; place[i] = next[u]; next[u] += size[i]; next[i] = place[i] + 1; }
    let mut item = vec![0u32; live]; let mut sz = vec![0u32; live]; for i in 0..live { item[place[i] as usize] = by_rank[i]; sz[place[i] as usize] = size[i]; }
    let mut sum = vec![0u32]; for &x in &item { sum.push(sum.last().unwrap() + weight[x as usize]); }
    let mut at = vec![NO; m]; for (p, &x) in item.iter().enumerate() { at[x as usize] = p as u32; } for x in 0..m { if num[x] != 0 { at[x] = at[rep[x] as usize]; } }
    let new = Rows::new(item.iter().map(|&x| { let mut v: Vec<u32> = needs.of(x).iter().filter(|&&y| cut.binary_search(&(x, y)).is_err()).map(|&y| at[y as usize]).collect(); v.sort_unstable(); v }));
    drop(needs);
    let mut count = vec![0u32; live]; new.all.iter().for_each(|&y| count[y as usize] += 1); for &r in &roots { count[at[r as usize] as usize] += 1 << 24; }
    let o = Order { size: sz, sum, needs: new, count, item, place: at, log: vec![], fallen: vec![], to: (0..live as u32).collect(), merged: vec![] };
    let r = roots.iter().map(|&r| o.place[r as usize]).collect(); (o, r)
}

/// The lines that fall when one node goes alone, in the graph with its circles (0 if nobody needs it). The order says it for a circle as a whole only.
pub fn alone(raw: &Raw) -> Vec<u32> {
    let m = raw.needs.ends.len(); let (mut rank, mut by_rank) = (vec![NO; m], vec![]);
    for &r in &raw.roots { if rank[r as usize] != NO { continue } rank[r as usize] = 0; let mut stack = vec![(r, 0usize)]; while let Some(top) = stack.last_mut() { let x = top.0; if let Some(&y) = raw.needs.of(x).get(top.1) { top.1 += 1; if rank[y as usize] == NO { rank[y as usize] = 0; stack.push((y, 0)); } } else { rank[x as usize] = by_rank.len() as u32; by_rank.push(x); stack.pop(); } } }
    // Dominators by rounds until nothing changes (Cooper, Harvey, Kennedy); `live` is the outside.
    let live = by_rank.len() as u32; let mut up = vec![NO; live as usize]; raw.roots.iter().for_each(|&r| up[rank[r as usize] as usize] = live);
    loop { let mut changed = false; for i in (0..live).rev() { if up[i as usize] == NO { continue } for &y in raw.needs.of(by_rank[i as usize]) { let c = rank[y as usize] as usize; let (mut a, mut b) = (up[c], i); if a == NO { up[c] = i; changed = true; continue } while a != b { if a < b { a = up[a as usize] } else { b = up[b as usize] } } if up[c] != a { up[c] = a; changed = true; } } } if !changed { break } }
    let mut sum: Vec<u32> = by_rank.iter().map(|&x| raw.weight[x as usize]).collect(); for i in 0..live as usize { if up[i] != live { sum[up[i] as usize] += sum[i]; } }
    let mut out = vec![0; m]; for (i, &x) in by_rank.iter().enumerate() { out[x as usize] = sum[i]; } out
}

/// What the checker reads: the table with place 0 for the outside (all places move up by one), then the raw graph with a witness for each of its edges, for each
/// edge of the table, and for each node an edge towards the head of its circle and one from it, with the steps left.
pub fn certificate(raw: &Raw, o: &Order, roots: &[u32], path: &Path) -> Res {
    let live = o.size.len(); let n = live + 1; let mut roots = roots.to_vec(); roots.sort_unstable(); roots.dedup(); let mut w: Vec<u32> = vec![];
    let (mut start, mut tgt, mut src) = (vec![0u32], vec![], vec![]);
    for &r in &roots { tgt.push(r + 1); src.push(0); } start.push(tgt.len() as u32);
    for x in 0..live as u32 { for &y in o.needs.of(x) { tgt.push(y + 1); src.push(x + 1); } start.push(tgt.len() as u32); }
    let stop: Vec<u32> = std::iter::once(n as u32).chain((0..live).map(|x| x as u32 + 1 + o.size[x])).collect();
    let mut up = vec![0u32; n]; let mut open = vec![0u32]; for y in 1..n as u32 { while open.len() > 1 && stop[*open.last().unwrap() as usize] <= y { open.pop(); } up[y as usize] = *open.last().unwrap(); open.push(y); }
    let (mut a, mut b) = (vec![NO; n], vec![0u32; n]); for (k, &y) in tgt.iter().enumerate() { let y = y as usize; if a[y] == NO { a[y] = k as u32; } b[y] = k as u32; } a[0] = 0;
    let edges = tgt.len(); w.extend([n as u32, edges as u32]); w.extend(&start); w.extend(&tgt); w.extend(src); w.extend(stop); w.push(0); w.extend((0..live as u32).map(|x| o.lines(x, x + 1))); w.push(0); w.extend(&o.sum); w.extend(up); w.extend(a); w.extend(b);
    // The raw graph.
    let m = raw.needs.ends.len(); let at: Vec<u32> = o.place.iter().map(|p| p.wrapping_add(1)).collect(); let k = raw.needs.all.len();
    let find = |p: u32, q: u32| { let (a, b) = (start[p as usize] as usize, start[p as usize + 1] as usize); (a + tgt[a..b].binary_search(&q).unwrap()) as u32 };
    let mut from = Vec::with_capacity(k); let mut hit = Vec::with_capacity(k); let mut back = vec![0u32; edges];
    for (i, &r) in raw.roots.iter().enumerate() { back[find(0, at[r as usize]) as usize] = i as u32; }
    for u in 0..m as u32 { for &v in raw.needs.of(u) { let (p, q) = (at[u as usize], at[v as usize]); hit.push(if p == 0 || p == q { 0 } else { let e = find(p, q); back[e as usize] = from.len() as u32; e }); from.push(u); } }
    // Two trees in each circle, from its first node: along the edges and against them.
    let mut head = vec![NO; n]; for v in 0..m { if at[v] != 0 && head[at[v] as usize] == NO { head[at[v] as usize] = v as u32; } } head[0] = 0;
    let turned = { let mut v: Vec<Vec<(u32, u32)>> = vec![vec![]; m]; let mut size = vec![0u32; n]; for v in 0..m { size[at[v] as usize] += 1; } for e in 0..k { let (x, y) = (from[e], raw.needs.all[e]); if at[x as usize] != 0 && at[x as usize] == at[y as usize] && size[at[x as usize] as usize] > 1 { v[y as usize].push((x, e as u32)); } } v };
    let mut trees = vec![];
    for against in [false, true] {
        let (mut edge, mut far) = (vec![0u32; m], vec![0u32; m]); let mut seen = vec![false; m]; let mut next: std::collections::VecDeque<u32> = head[1..].iter().copied().collect(); next.iter().for_each(|&h| seen[h as usize] = true);
        while let Some(x) = next.pop_front() {
            let mut go = |y: u32, e: u32| if !seen[y as usize] { seen[y as usize] = true; edge[y as usize] = e; far[y as usize] = far[x as usize] + 1; next.push_back(y); };
            if against { for &(y, e) in &turned[x as usize] { go(y, e); } } else { let s = if x == 0 { 0 } else { raw.needs.ends[x as usize - 1] }; for (i, &y) in raw.needs.of(x).iter().enumerate() { if at[y as usize] == at[x as usize] { go(y, s + i as u32); } } }
        }
        trees.push(edge); trees.push(far);
    }
    w.extend([m as u32, k as u32, raw.roots.len() as u32]); w.extend(from); w.extend(&raw.needs.all); w.extend(hit); w.extend(&at); w.extend(&raw.roots); w.extend(raw.roots.iter().map(|&r| find(0, at[r as usize]))); w.extend(back); w.extend(head); for t in trees { w.extend(t); }
    use std::io::Write; let mut f = std::io::BufWriter::new(std::fs::File::create(path)?); for x in w { f.write_all(&x.to_le_bytes())?; } f.flush()?; Ok(())
}

/// The order of a graph, certified. CHECKER: the compiled `proof/order/Run.lean`.
pub fn certified(raw: &Raw, work: &Path) -> Res<Order> {
    std::fs::create_dir_all(work)?; let (o, roots) = build(raw); let file = work.join("order.bin"); certificate(raw, &o, &roots, &file)?;
    let checker = std::env::var("CHECKER").map_err(|_| "CHECKER is not set: without the proved checker no answer")?;
    let yes = std::process::Command::new(checker).arg("full").arg(&file).status()?; if std::env::var("KEEP").is_err() { std::fs::remove_file(&file)?; }
    if yes.success() { Ok(o) } else { Err("the checker says no: this order is wrong".into()) }
}

/// The graph of the export: 2d what declaration d says (a definition with its body), 2d + 1 the proof of a theorem.
fn terms(graph: &str, list: &str, frozen: &str) -> Res<Raw> {
    let list = std::fs::read_to_string(list)?;
    let frozen = std::fs::read_to_string(frozen)?;
    let mut file_of: HashMap<&str, u32> = HashMap::new(); let mut files: Vec<&str> = vec![];
    let (mut public, mut private): (HashMap<&str, u32>, HashMap<(&str, &str), u32>) = Default::default();
    struct Decl<'a> { file: u32, line: u32, kind: &'a str, name: &'a str, code: u32 }
    let mut decls: Vec<Decl> = vec![];
    let modules: HashMap<String, &str> = list.lines().filter_map(|l| l.split('\t').nth(1)).map(|p| (p.trim_end_matches(".lean").replace('/', "."), p)).collect();
    for l in list.lines() {
        let c: Vec<&str> = l.split('\t').collect(); if c[6] != "used" { continue }
        let f = *file_of.entry(c[1]).or_insert_with(|| { files.push(c[1]); files.len() as u32 - 1 }); let d = decls.len() as u32;
        for n in c[5].split(' ') { public.insert(n, d); private.insert((c[1], n), d); }
        decls.push(Decl { file: f, line: c[2].parse()?, kind: c[4], name: c[5].split(' ').next().unwrap(), code: c[8].parse()? });
    }
    let facts = std::fs::read_to_string(format!("{graph}/facts.tsv"))?;
    let owner = |name: &str| -> u32 {
        let (m, mut n) = if let Some(r) = name.strip_prefix("_private.") { match r.split_once(".0.") { Some((m, n)) => (modules.get(m).copied(), n), None => (None, r) } } else { (None, name) };
        if name.starts_with("_private.") && m.is_none() { return NO }
        loop { if let Some(&d) = match m { Some(m) => private.get(&(m, n)), None => public.get(n) } { return d } match n.rfind('.') { Some(i) => n = &n[..i], None => return NO } }
    };
    let (mut of, mut theorem, mut names) = (vec![], vec![], vec![]);
    for l in facts.lines().skip(1) { let mut c = l.split('\t').skip(1); let k = c.next().unwrap(); let n = c.next().unwrap(); let d = owner(n); of.push(d); theorem.push(k == "theorem"); names.push((n, c.next().unwrap())); }
    let n = of.len();
    let word = |v: Vec<u8>| -> Vec<u32> { v.chunks_exact(4).map(|b| u32::from_le_bytes(b.try_into().unwrap())).collect() };
    let cited = word(std::fs::read(format!("{graph}/cited"))?); let ends: Vec<usize> = std::fs::read(format!("{graph}/cited.ends"))?.chunks_exact(8).map(|b| u64::from_le_bytes(b.try_into().unwrap()) as usize).collect();
    let part = |c: usize, p: usize| { let k = 2 * c + p; &cited[if k == 0 { 0 } else { ends[k - 1] }..ends[k]] };
    // What Lean made without a written owner (instances without a name) and rests on gln is a declaration of no lines; the rest is library.
    for c in 0..n { if of[c] == NO && (0..2).any(|p| part(c, p).iter().any(|&q| (q as usize) < c && of[q as usize] != NO)) { of[c] = decls.len() as u32; decls.push(Decl { file: NO, line: 0, kind: if theorem[c] { "theorem" } else { "made" }, name: names[c].0, code: 0 }); } }
    // 2. Two nodes each: 2d what it says (a definition with its body), 2d+1 the proof of a theorem.
    let m = 2 * decls.len(); let mut needs: Vec<Vec<u32>> = vec![vec![]; m];
    let mut main_name = vec![NO; decls.len()]; // its constant with its own name
    for c in 0..n {
        let d = of[c]; if d == NO { continue } let th = decls[d as usize].kind == "theorem";
        if main_name[d as usize] == NO && (names[c].0 == decls[d as usize].name || names[c].0.ends_with(&format!(".0.{}", decls[d as usize].name))) { main_name[d as usize] = c as u32; }
        // Helpers that a theorem's proof made belong to the proof.
        let helper = th && main_name[d as usize] != c as u32 && !(names[c].0 == decls[d as usize].name);
        for p in 0..2 { let node = 2 * d + u32::from(th && (p == 1 || helper)); needs[node as usize].extend(part(c, p).iter().map(|&q| of[q as usize]).filter(|&q| q != NO && q != d).map(|q| 2 * q)); }
    }
    for (i, v) in needs.iter_mut().enumerate() { if i % 2 == 0 && decls[i / 2].kind == "theorem" { v.push(i as u32 + 1); } v.sort_unstable(); v.dedup(); v.shrink_to_fit(); }
    drop(cited); drop(ends);
    let needs = Rows::new(needs.into_iter());
    let roots: Vec<u32> = { let inside = frozen.split("_names\"").skip(1).flat_map(|s| s.split(']').next().unwrap().split('"').skip(1).step_by(2)); inside.map(|s| owner(s)).filter(|&d| d != NO).map(|d| 2 * d).collect() };
    let names = decls.iter().flat_map(|d| [d.name.to_string(), format!("{} (proof)", d.name)]).collect(); let weight = decls.iter().flat_map(|d| [d.code, 0]).collect();
    Ok(Raw { needs, roots, weight, names })
}

/// Questions: `what X`: all that falls with X; `who X`: what holds X alone, from X outwards; `lines X Y ..`: lines if all of them go.
pub fn ask(o: &mut Order, raw: &Raw, questions: &[&str]) -> Res {
    let mut by: HashMap<&str, u32> = HashMap::new(); for (i, n) in raw.names.iter().enumerate() { if o.place[i] != NO { by.entry(n).or_insert(o.place[i]); } }
    for q in questions {
        let (word, rest) = q.split_once(' ').ok_or("a question is `what NAME`, `who NAME` or `lines NAME ..`")?;
        let at = |n: &str| by.get(n).copied().ok_or(format!("not known, or needed by nobody: {n}")); let name = |p: u32| &raw.names[o.item[p as usize] as usize];
        match word {
            "what" => { let x = at(rest)?; let s = o.size[x as usize]; println!("{rest}: {} places, {} lines", s, o.alone(x)); for p in (x + 1..x + s).take(200) { println!("  {}\t{}", o.lines(p, p + 1), name(p)); } }
            "who" => { let x = at(rest)?; let mut p = x; println!("{rest}"); while p > 0 { p -= 1; if o.holds(p, x) { println!("  {}\t{}", o.alone(p), name(p)); } } }
            "lines" => { let xs = rest.split(' ').map(at).collect::<Result<Vec<_>, _>>()?; let l = o.out(&xs); println!("{rest}: {l} lines, {} places", o.fallen.len()); o.undo(); }
            "circle" => { let (x, y) = rest.split_once(' ').ok_or("circle X Y")?; println!("{y} for {x}: {}", if o.rests(at(y)?, at(x)?, &mut vec![NO; o.size.len()], 0, &mut 0) { "a circle" } else { "no circle" }); }
            "trial" => trial(o, raw, rest.parse()?)?,
            _ => return Err(format!("not a question: {q}").into()),
        }
    }
    Ok(())
}

/// `circle` on random pairs against a plain walk over the graph as it is.
fn trial(o: &Order, raw: &Raw, count: usize) -> Res {
    let known: Vec<u32> = (0..o.place.len() as u32).filter(|&x| o.place[x as usize] != NO).collect(); let (mut r, mut walks) = (88172645463325252u64, 0);
    let mut one = || { r ^= r << 13; r ^= r >> 7; r ^= r << 17; known[(r % known.len() as u64) as usize] }; let pairs: Vec<(u32, u32)> = (0..count).map(|_| (one(), one())).collect();
    let t = std::time::Instant::now(); let mut seen = vec![NO; o.size.len()]; let fast: Vec<bool> = pairs.iter().enumerate().map(|(k, &(x, y))| o.rests(o.place[y as usize], o.place[x as usize], &mut seen, k as u32, &mut walks)).collect(); let a = t.elapsed();
    let t = std::time::Instant::now(); let mut seen = vec![NO; o.place.len()];
    let slow: Vec<bool> = pairs.iter().enumerate().map(|(k, &(x, y))| { let mut s = vec![y]; while let Some(z) = s.pop() { if z == x { return true } for &w in raw.needs.of(z) { if seen[w as usize] != k as u32 { seen[w as usize] = k as u32; s.push(w); } } } false }).collect();
    let wrong = fast.iter().zip(&slow).filter(|x| x.0 != x.1).count(); println!("{count} random pairs, {} circles, {wrong} answers differ; the order {a:.1?} ({walks} walks), plain walks {:.1?}", slow.iter().filter(|x| **x).count(), t.elapsed());
    if wrong == 0 { Ok(()) } else { Err("the order answers wrong".into()) }
}

pub fn order_terms(graph: &str, list: &str, frozen: &str, work: &Path, questions: &[&str]) -> Res {
    let raw = terms(graph, list, frozen)?; let mut o = certified(&raw, work)?; ask(&mut o, &raw, questions)
}
