//! Random small cases for the rule of `plan.rs`, against the rule proved in `proof/Plan.lean`. `random` writes them twice: as an export with its plan, which `plan` reads
//! by its usual entrance, and as numbers for `proof/Run.lean`. `judge` compares the answers, test by test, and what the plan makes of each case.
use crate::Res;
use crate::line::{self, Expr, Kind, Level, Line, Part};
use crate::pack::Packer;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::io::Write as _;
use std::path::Path;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ z >> 30).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ z >> 27).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ z >> 31
    }
    fn to(&mut self, n: usize) -> usize { (self.next() >> 8) as usize % n }
    fn yes(&mut self, percent: usize) -> bool { self.to(100) < percent }
    fn of<T: Copy>(&mut self, v: &[T]) -> Option<T> { if v.is_empty() { None } else { Some(v[self.to(v.len())]) } }
}

#[derive(Clone, PartialEq)]
enum T { Var(u32), Sort(u32), Const(usize), App(Box<T>, Box<T>), Lam(Box<T>, Box<T>), Pi(Box<T>, Box<T>) }
impl T {
    fn names(&self, out: &mut Vec<usize>) {
        match self { T::Const(c) => out.push(*c), T::App(a, b) | T::Lam(a, b) | T::Pi(a, b) => { a.names(out); b.names(out) } _ => {} }
    }
    fn map(&self, f: &mut impl FnMut(usize) -> usize) -> T {
        let mut two = |a: &T, b: &T| (Box::new(a.map(f)), Box::new(b.map(f)));
        match self {
            T::App(a, b) => { let (a, b) = two(a, b); T::App(a, b) }
            T::Lam(a, b) => { let (a, b) = two(a, b); T::Lam(a, b) }
            T::Pi(a, b) => { let (a, b) = two(a, b); T::Pi(a, b) }
            T::Const(c) => T::Const(f(*c)),
            x => x.clone(),
        }
    }
    fn numbers(&self, out: &mut String) {
        let (k, x) = match self { T::Var(i) => (0, *i as usize), T::Sort(u) => (1, *u as usize), T::Const(c) => (2, *c), T::App(..) => (3, 0), T::Lam(..) => (4, 0), T::Pi(..) => (5, 0) };
        *out += &if k < 3 { format!(" {k} {x}") } else { format!(" {k}") };
        if let T::App(a, b) | T::Lam(a, b) | T::Pi(a, b) = self { a.numbers(out); b.numbers(out) }
    }
    fn random(r: &mut Rng, seen: &[usize], depth: u32, under: u32) -> T {
        match r.to(if depth == 0 { 6 } else { 10 }) {
            0 => T::Sort(r.to(2) as u32),
            1 if under > 0 => T::Var(r.to(under as usize) as u32),
            0..=5 => r.of(seen).map_or(T::Sort(0), T::Const),
            k => {
                let a = Box::new(T::random(r, seen, depth - 1, under));
                let b = Box::new(T::random(r, seen, depth - 1, under + u32::from(k > 7)));
                match k { 6 | 7 => T::App(a, b), 8 => T::Lam(a, b), _ => T::Pi(a, b) }
            }
        }
    }
}

#[derive(Clone)]
struct D { kind: Kind, ty: T, value: Option<T>, file: usize, line: usize, class: usize }
/// Not there at all; and in the text but not in the export.
const NOWHERE: usize = 90;
const TEXT_ONLY: usize = 91;
#[derive(Clone, Copy, PartialEq)]
enum Row { Into(usize, usize), Cites(usize, usize), Proof(usize), Drop(usize) }

struct Case { decls: Vec<D>, imports: Vec<(usize, usize)>, frozen: Vec<usize>, rows: Vec<Row> }

fn environment(r: &mut Rng) -> (Vec<D>, Vec<(usize, usize)>, Vec<Vec<bool>>) {
    let m = 1 + r.to(5);
    let mut imports = vec![];
    let mut above = vec![vec![false; m]; m];
    for i in 0..m {
        for j in 0..i { if r.yes(40) || (j + 1 == i && r.yes(50)) { imports.push((i, j)); above[i][j] = true; for k in 0..m { above[i][k] |= above[j][k] } } }
    }
    // a file that only imports others
    let bare = if m > 2 && r.yes(30) { r.to(m) } else { m };
    let (mut decls, mut lines): (Vec<D>, Vec<usize>) = (vec![], vec![0; m]);
    let n = 3 + r.to(10);
    while decls.len() < n {
        let i = decls.len();
        let file = r.to(m);
        if file == bare { continue }
        let seen: Vec<usize> = (0..i).filter(|&j| decls[j].file == file || above[file][decls[j].file]).collect();
        let theorems: Vec<usize> = seen.iter().copied().filter(|&j| decls[j].kind == Kind::Theorem).collect();
        let term = |r: &mut Rng, d| T::random(r, &seen, d, 0);
        let near: Vec<usize> = theorems.iter().copied().filter(|&j| decls[j].file == file).collect();
        let (mut kind, mut ty, mut value, mut class) = match r.to(100) {
            k if k < 12 || seen.is_empty() => (Kind::Axiom, if r.yes(50) { T::Sort(0) } else { term(r, 1) }, None, i),
            // a copy of one that is there, which mentions other copies
            13..=57 => {
                let d = decls[r.of(&seen).unwrap()].clone();
                let mut turn = |c: usize| if r.yes(50) { c } else { let v: Vec<usize> = seen.iter().copied().filter(|&j| decls[j].class == decls[c].class).collect(); r.of(&v).unwrap() };
                let (ty, value) = (d.ty.map(&mut turn), d.value.map(|v| v.map(&mut turn)));
                if d.kind == Kind::Axiom && r.yes(60) { (Kind::Theorem, ty, Some(term(r, 1)), d.class) }
                else if d.kind == Kind::Theorem && r.yes(50) { (d.kind, ty, Some(term(r, 2)), d.class) }
                else { (d.kind, ty, value, d.class) }
            }
            // a theorem whose proof is another one
            58..=75 if !theorems.is_empty() => {
                let q = if r.yes(85) { r.of(&near) } else { None }.or_else(|| r.of(&theorems)).unwrap();
                let v = T::Const(q);
                (Kind::Theorem, decls[q].ty.clone(), Some(if r.yes(80) { v } else { T::App(Box::new(v), Box::new(term(r, 0))) }), decls[q].class)
            }
            k if k < 85 => (Kind::Def, if r.yes(50) { T::Sort(0) } else { term(r, 1) }, Some(term(r, 2)), i),
            _ => (Kind::Theorem, term(r, 2), Some(term(r, 2)), i),
        };
        if r.yes(6) {
            class = i;
            match r.to(3) {
                0 => ty = term(r, 1),
                1 => if value.is_some() { value = Some(term(r, 1)) },
                _ => { kind = [Kind::Axiom, Kind::Def, Kind::Theorem][r.to(3)]; value = if kind == Kind::Axiom { None } else { value.or_else(|| Some(term(r, 1))) } }
            }
        }
        lines[file] += 1 + r.to(3);
        decls.push(D { kind, ty, value, file, line: lines[file], class });
    }
    (decls, imports, above)
}

/// The rows that make `a` and `b` the same: `a` goes to the one kept of its class, and so does everything in which the two differ.
fn merge(decls: &[D], keep: &HashMap<usize, usize>, a: usize, b: usize, rows: &mut Vec<Row>) {
    fn pairs(a: &T, b: &T, out: &mut Vec<(usize, usize)>) {
        match (a, b) {
            (T::Const(x), T::Const(y)) if x != y => out.push((*x, *y)),
            (T::App(a, c), T::App(b, d)) | (T::Lam(a, c), T::Lam(b, d)) | (T::Pi(a, c), T::Pi(b, d)) => { pairs(a, b, out); pairs(c, d, out) }
            _ => {}
        }
    }
    let to = |c: usize| *keep.get(&decls[c].class).unwrap_or(&c);
    for x in [a, b] {
        let y = to(x);
        if x == y || rows.contains(&Row::Into(x, y)) { continue }
        rows.push(Row::Into(x, y));
        let mut more = vec![];
        pairs(&decls[x].ty, &decls[y].ty, &mut more);
        if decls[x].kind == Kind::Def { if let (Some(v), Some(w)) = (&decls[x].value, &decls[y].value) { pairs(v, w, &mut more) } }
        for (x, y) in more { if decls[x].class == decls[y].class { merge(decls, keep, x, y, rows) } }
    }
}

fn users(decls: &[D], c: usize) -> Vec<usize> {
    (0..decls.len()).filter(|&i| { let mut v = vec![]; decls[i].ty.names(&mut v); if let Some(x) = &decls[i].value { x.names(&mut v) } v.contains(&c) }).collect()
}

fn case(r: &mut Rng) -> Case {
    let (decls, imports, _) = environment(r);
    let n = decls.len();
    let mut keep = HashMap::new();
    for c in 0..n { let v: Vec<usize> = (0..n).filter(|&j| decls[j].class == c).collect(); let w: Vec<usize> = v.iter().copied().filter(|&j| decls[j].kind != Kind::Axiom).collect(); let v = if w.is_empty() || r.yes(5) { v } else { w }; if !v.is_empty() { keep.insert(c, if r.yes(75) { v[0] } else { r.of(&v).unwrap() }); } }
    let twins: Vec<(usize, usize)> = (0..n).flat_map(|a| (0..n).map(move |b| (a, b))).filter(|&(a, b)| a != b && decls[a].class == decls[b].class).collect();
    let mut rows = vec![];
    let free = |rows: &[Row], a: usize| !rows.iter().any(|w| match *w { Row::Into(x, _) | Row::Cites(x, _) | Row::Proof(x) | Row::Drop(x) => x == a });
    for _ in 0..1 + r.to(4) {
        match r.to(10) {
            0..=3 => if let Some((a, b)) = r.of(&twins) { let mut w = rows.clone(); merge(&decls, &keep, a, b, &mut w); if w[rows.len()..].iter().all(|x| matches!(x, Row::Into(a, _) if free(&rows, *a))) { rows = w } },
            4 | 5 => {
                let v: Vec<_> = twins.iter().copied().filter(|&(a, b)| decls[a].kind == Kind::Theorem && decls[b].kind == Kind::Theorem && (b < a || r.yes(15)) && free(&rows, a)).collect();
                let unlike: Vec<_> = v.iter().copied().filter(|&(a, b)| decls[a].ty != decls[b].ty).collect();
                let v = if r.yes(70) && !unlike.is_empty() { unlike } else { v };
                if let Some((a, b)) = r.of(&v) { rows.push(Row::Cites(a, b)) }
            }
            6 | 7 => {
                let v: Vec<_> = twins.iter().copied().filter(|&(a, b)| (decls[b].kind == Kind::Theorem || r.yes(5)) && decls[a].value.as_ref().is_some_and(|v| { let mut w = vec![]; v.names(&mut w); w.contains(&b) }) && decls[a].file == decls[b].file && free(&rows, a) && free(&rows, b)).collect();
                if let Some((a, _)) = r.of(&v) { rows.push(Row::Proof(a)) }
            }
            _ => {
                let gone = |rows: &[Row], c: usize| rows.contains(&Row::Drop(c));
                let v: Vec<usize> = (0..n).filter(|&c| free(&rows, c) && users(&decls, c).iter().all(|&u| gone(&rows, u) || rows.iter().any(|w| match *w { Row::Into(a, _) => a == u, Row::Cites(a, _) => a == u && { let mut v = vec![]; decls[a].ty.names(&mut v); !v.contains(&c) }, _ => false }))).collect();
                let c = if r.yes(85) { r.of(&v) } else { let w: Vec<usize> = (0..n).filter(|&c| free(&rows, c)).collect(); r.of(&w) };
                if let Some(c) = c { rows.push(Row::Drop(c)) }
            }
        }
    }
    if r.yes(22) {
        let (a, b, c) = (r.to(n), r.to(n), r.to(n));
        match r.to(16) {
            0 => if let Some(w) = r.of(&rows) { rows.push(w) },
            1 => rows.extend([Row::Into(a, b), Row::Into(a, c)]),
            2 => rows.push(Row::Into(a, [NOWHERE, TEXT_ONLY][r.to(2)])),
            3 => rows.push([Row::Into(NOWHERE, a), Row::Cites(TEXT_ONLY, a), Row::Cites(a, NOWHERE), Row::Proof(NOWHERE)][r.to(4)]),
            4 => rows.push(Row::Drop([NOWHERE, TEXT_ONLY][r.to(2)])),
            5 => rows.extend([Row::Into(a, b), Row::Into(b, a)]),
            6 => rows.extend([Row::Into(a, b), Row::Into(b, c), Row::Into(c, a)]),
            7 => { rows.extend([Row::Into(a, b), Row::Into(b, a)]); rows.push(Row::Into(c, a)) }
            8 => rows.push(Row::Into(a, a)),
            9 | 10 => rows.push(Row::Into(a, b)),
            11 => rows.push(Row::Cites(a, b)),
            12 => rows.push(Row::Proof(a)),
            13 => if let Some((a, b)) = r.of(&twins) { rows.push(Row::Into(a, b)) },
            14 => if let Some(Row::Into(_, b) | Row::Cites(_, b)) = r.of(&rows) { rows.push(Row::Drop(b)) },
            _ => { let v: Vec<_> = twins.iter().copied().filter(|x| decls[x.0].kind == Kind::Theorem).collect(); if let Some((a, b)) = r.of(&v) { rows.extend([Row::Cites(a, b), Row::Proof(a)]) } }
        }
    }
    for i in (1..rows.len()).rev() { rows.swap(i, r.to(i + 1)) }
    // frozen: mostly theorems whose statement reaches nothing that goes
    let mut frozen = vec![];
    for _ in 0..r.to(3) {
        let ok = |f: usize| {
            let (mut cone, mut todo) = (HashSet::new(), vec![f]);
            while let Some(c) = todo.pop() { if cone.insert(c) { decls[c].ty.names(&mut todo); if let (Kind::Def, Some(v)) = (decls[c].kind, &decls[c].value) { v.names(&mut todo) } } }
            rows.iter().all(|w| match *w { Row::Into(a, _) | Row::Drop(a) => !cone.contains(&a), _ => true })
        };
        let v: Vec<usize> = (0..n).filter(|&f| decls[f].kind == Kind::Theorem && ok(f)).collect();
        if r.yes(85) { frozen.extend(r.of(&v)) } else if r.yes(5) { frozen.push(NOWHERE) } else { frozen.push(r.to(n)) }
    }
    Case { decls, imports, frozen, rows }
}

/// The plan as `Plan.lean` has it. `a := its proof` names no proof, so it is found here: what the proof of `a` cites and what says the same, in the same file; then what that
/// cites, and so on, as long as no other row takes it away. All on the way go into `a`, and the last one's proof is moved.
fn plan_of(c: &Case) -> (Vec<(usize, usize)>, Vec<(usize, usize)>, Vec<(usize, usize)>, Vec<usize>) {
    let (mut into, mut cites, mut moved, mut drop) = (vec![], vec![], vec![], vec![]);
    let mut to: HashMap<usize, usize> = HashMap::new();
    for w in &c.rows { match *w {
        Row::Into(a, b) => { into.push((a, b)); if a != b && a < NOWHERE && b < NOWHERE { to.insert(a, b); } }
        Row::Cites(a, b) => cites.push((a, b)),
        // the checker says nothing: no final theorem uses it, so the model has no terms for it
        Row::Drop(TEXT_ONLY) => {}
        Row::Drop(a) => drop.push(a),
        Row::Proof(_) => {}
    } }
    for w in &c.rows {
        let Row::Proof(a) = *w else { continue };
        if a >= NOWHERE { moved.push((a, a)); continue }
        let (mut p, mut way) = (a, vec![]);
        loop {
            let mut v = vec![];
            if let Some(x) = &c.decls[p].value { x.names(&mut v) }
            v.sort_unstable();
            let next = v.into_iter().find(|&q| q != a && to.get(&q).is_none_or(|&t| t == a) && c.decls[q].file == c.decls[a].file && c.decls[q].ty == c.decls[a].ty);
            let Some(q) = next else { break };
            way.push(q);
            p = q;
        }
        for &q in &way { to.insert(q, a); if let Some(i) = into.iter().position(|x| *x == (q, a)) { into.remove(i); } if q != p { into.push((q, a)) } }
        moved.push((a, p));
    }
    (into, cites, moved, drop)
}

struct Out { packer: Packer, names: HashMap<String, u32>, terms: HashMap<(u8, u32, u32), u32>, next: (u32, u32) }
impl Out {
    fn name(&mut self, prefix: u32, s: &str) -> Res<u32> {
        let key = format!("{prefix} {s}");
        if let Some(&i) = self.names.get(&key) { return Ok(i) }
        self.next.0 += 1;
        self.packer.add(Line::Name { id: self.next.0, prefix, part: Part::Text(s.into()) })?;
        self.names.insert(key, self.next.0);
        Ok(self.next.0)
    }
    fn decl(&mut self, s: &str) -> Res<u32> { let r = self.name(0, "Results")?; self.name(r, s) }
    fn term(&mut self, t: &T, case: usize) -> Res<u32> {
        let key = match t {
            T::Var(i) => (0, *i, 0),
            T::Sort(u) => (1, *u, 0),
            T::Const(c) => (2, self.decl(&format!("C{case}n{c}"))?, 0),
            T::App(a, b) => (3, self.term(a, case)?, self.term(b, case)?),
            T::Lam(a, b) => (4, self.term(a, case)?, self.term(b, case)?),
            T::Pi(a, b) => (5, self.term(a, case)?, self.term(b, case)?),
        };
        if let Some(&i) = self.terms.get(&key) { return Ok(i) }
        let (_, a, b) = key;
        let id = self.next.1;
        self.packer.add(Line::Expr { id, expr: match key.0 {
            0 => Expr::Var(a), 1 => Expr::Sort(a), 2 => Expr::Const { name: a, levels: vec![] },
            3 => Expr::App { fun: a, arg: b }, 4 => Expr::Lam { ty: a, body: b }, _ => Expr::Pi { ty: a, body: b },
        } })?;
        self.next.1 += 1;
        self.terms.insert(key, id);
        Ok(id)
    }
}

pub fn random(seed: u64, first: usize, count: usize, dir: &Path) -> Res {
    std::fs::create_dir_all(dir)?;
    let file = |name: &str| -> Res<std::io::BufWriter<std::fs::File>> { Ok(std::io::BufWriter::new(std::fs::File::create(dir.join(name))?)) };
    let (mut numbers, mut text, mut imports, mut plan) = (file("cases.txt")?, file("declarations.tsv")?, file("imports.tsv")?, file("plan.tsv")?);
    let mut frozen: Vec<String> = vec![];
    let mut o = Out { packer: Packer::new(dir)?, names: HashMap::new(), terms: HashMap::new(), next: (0, 0) };
    o.packer.add(Line::Level { id: 1, level: Level::Succ(0) })?;
    for k in first..first + count {
        let c = case(&mut Rng(seed ^ (k as u64).wrapping_mul(0x2545_f491_4f6c_dd1d)));
        let name = |i: usize| format!("Results.C{k}n{i}");
        let path = |f: usize| format!("C{k}f{f}.lean");
        let mut s = format!("{k} {}", c.decls.len());
        for (i, d) in c.decls.iter().enumerate() {
            s += match d.kind { Kind::Axiom => " 0", Kind::Def => " 1", _ => " 2" };
            d.ty.numbers(&mut s);
            if let Some(v) = &d.value { v.numbers(&mut s) }
            let (ty, values) = (o.term(&d.ty, k)?, d.value.iter().map(|v| o.term(v, k)).collect::<Res<Vec<_>>>()?);
            let id = o.decl(&format!("C{k}n{i}"))?;
            o.packer.add(Line::Decls(vec![line::Decl { kind: d.kind, name: id, levels: vec![], ty, values }]))?;
            writeln!(text, "M\t{}\t{}\t{}\t{}\t{}\tused\t", path(d.file), d.line, d.line, d.kind.text(), name(i))?;
        }
        if !c.decls.is_empty() { writeln!(text, "M\t{}\t{}\t{}\ttheorem\t{}\tunused\t", path(c.decls[0].file), 99, 99, name(TEXT_ONLY))? }
        let pairs = |v: &[(usize, usize)]| v.iter().fold(format!(" {}", v.len()), |s, x| s + &format!(" {} {}", x.0, x.1));
        let singles = |v: &[usize]| v.iter().fold(format!(" {}", v.len()), |s, x| s + &format!(" {x}"));
        s += &pairs(&c.imports);
        s += &pairs(&c.decls.iter().map(|d| (d.file, d.line)).collect::<Vec<_>>());
        s += &singles(&c.frozen);
        let (into, cites, moved, drop) = plan_of(&c);
        s += &(pairs(&into) + &pairs(&cites) + &pairs(&moved) + &singles(&drop));
        writeln!(numbers, "{s}")?;
        for &(a, b) in &c.imports { writeln!(imports, "{}\t{}", path(a), path(b))? }
        frozen.extend(c.frozen.iter().map(|&f| name(f)));
        for w in &c.rows {
            let (row, a) = match *w { Row::Into(a, b) => (format!("{} -> {}", name(a), name(b)), a), Row::Cites(a, b) => (format!("{} := @{}", name(a), name(b)), a), Row::Proof(a) => (format!("{} := its proof", name(a)), a), Row::Drop(a) => (name(a), a) };
            writeln!(plan, "{row}\t{}", c.decls.get(a).map_or(path(0), |d| path(d.file)))?;
        }
    }
    o.packer.finish()?;
    std::fs::write(dir.join("frozen.json"), serde_json::json!({ "theorem_names": frozen }).to_string())?;
    [numbers, text, imports, plan].iter_mut().try_for_each(|f| f.flush())?;
    crate::facts::facts(dir, dir, 2)
}

/// The test of `Plan.lean` that an alarm of the checker stands for.
fn test(alarm: &str) -> &'static str {
    match alarm {
        "unknown" | "not-exported" | "kept-not-exported" => "unknown",
        "twice" | "no-proof" => "twice",
        "stand-in-gone" | "row-circle" | "itself" => "gone",
        "kind" | "statement" | "value" => "differ",
        "needs-deleted" => "deleted",
        "circle" => "circle",
        "file-circle" | "stands-later" => "files",
        "frozen" | "frozen-proof" | "frozen-not-found" => "frozen",
        _ => "other",
    }
}
const TESTS: [&str; 8] = ["unknown", "twice", "gone", "differ", "deleted", "circle", "files", "frozen"];

/// DIR has `lean.tsv` from `proof/Run.lean`, and `OUT.tsv`, `OUT.tsv.made` from `plan`. Prints the branches reached and the differences by kind, each with the first case numbers.
pub fn judge(dirs: &[&str]) -> Res {
    let case = |s: &str| -> Option<usize> { let (_, r) = s.split_once('C')?; r[..r.find(|c: char| !c.is_ascii_digit())?].parse().ok() };
    let mut reached: BTreeMap<String, [usize; 2]> = BTreeMap::new();
    let mut alarms: BTreeMap<String, usize> = BTreeMap::new();
    let mut both: BTreeMap<&str, [usize; 4]> = BTreeMap::new();
    let mut differ: BTreeMap<String, (usize, Vec<usize>)> = BTreeMap::new();
    let mut design: BTreeMap<&str, usize> = BTreeMap::new();
    let mut strict: BTreeMap<String, usize> = BTreeMap::new();
    let (mut n, mut answers, mut same_made) = (0, [0usize; 4], 0);
    for dir in dirs {
        let read = |f: &str| std::fs::read_to_string(Path::new(dir).join(f)).map_err(|e| format!("{dir}/{f}: {e}"));
        let mut rust: HashMap<usize, HashSet<String>> = HashMap::new();
        for l in read("OUT.tsv")?.lines() { let a = l.split('\t').next().unwrap(); rust.entry(case(l).ok_or(format!("no case in {l}"))?).or_default().insert(a.to_string()); }
        let mut made: HashMap<usize, Vec<String>> = HashMap::new();
        for l in read("OUT.tsv.made")?.lines() { let (k, s) = l.split_once('\t').unwrap(); made.entry(k.parse()?).or_default().push(s.to_string()); }
        for l in read("lean.tsv")?.lines() {
            let w: Vec<&str> = l.split('\t').collect();
            let (k, lean, flags): (usize, bool, HashSet<&str>) = (w[0].parse()?, w[1] == "yes", w[2].split(' ').filter(|s| !s.is_empty()).collect());
            n += 1;
            let none = HashSet::new();
            let found = rust.get(&k).unwrap_or(&none);
            let ours: HashSet<&str> = found.iter().map(|a| test(a)).collect();
            found.iter().for_each(|a| *alarms.entry(a.clone()).or_default() += 1);
            flags.iter().for_each(|f| reached.entry(f.to_string()).or_default()[usize::from(lean)] += 1);
            let yes = found.is_empty();
            answers[2 * usize::from(lean) + usize::from(yes)] += 1;
            if flags.contains("alarm-but-certified") { *strict.entry(TESTS.into_iter().filter(|t| flags.contains(t)).collect::<Vec<_>>().join(" ")).or_default() += 1 }
            let mut say = |s: String| { let d = differ.entry(s).or_default(); d.0 += 1; if d.1.len() < 6 { d.1.push(k) } };
            // a name that is not there, or two rows for one declaration: what the other tests see depends on which row counts, so only yes or no
            let no_names = found.contains("itself") || flags.contains("unknown") || ours.contains("unknown");
            let loose = no_names || flags.contains("row-circle") || found.contains("row-circle") || flags.contains("unknown") || flags.contains("twice") || ours.contains("unknown") || ours.contains("twice");
            if lean != yes {
                let why: Vec<&str> = TESTS.into_iter().filter(|t| flags.contains(t) || ours.contains(t)).collect();
                let part: Vec<&&str> = { let mut v: Vec<_> = flags.iter().filter(|f| f.contains("unknown:") || f.contains("certified") || f.contains("row-circle")).collect(); v.sort(); v };
                say(format!("ANSWER lean {} rust {}: {why:?} {part:?}", w[1], if yes { "yes" } else { "no" }));
            }
            for t in TESTS {
                let (a, b) = (flags.contains(t), ours.contains(t));
                if t == "twice" && no_names || loose && t != "unknown" && t != "twice" { continue }
                both.entry(t).or_default()[2 * usize::from(a) + usize::from(b)] += 1;
                // by design: what mentions itself stands not below itself; a definition made to cite is no matter of the frozen ones only
                if t == "files" && a && !b && flags.contains("circle") && ours.contains("circle") && !flags.contains("files:circle") { *design.entry("what mentions itself: Lean says circle and files, the checker circle").or_default() += 1; continue }
                if t == "frozen" && a && !b && flags.contains("frozen:changed") && ours.contains("differ") { *design.entry("a frozen definition that shall cite: Lean says differ and frozen, the checker kind").or_default() += 1; continue }
                if a != b { say(format!("reason {t}: lean {a} rust {b}")) }
            }
            if !loose && !flags.contains("row-circle") {
                if made.get(&k).is_some_and(|m| m.join(" ") == w[3]) { same_made += 1 } else { say("result: what the plan makes".into()) }
            }
        }
    }
    println!("{n} cases; both no {}, only Rust yes {}, only Lean yes {}, both yes {}; result compared and equal {same_made}", answers[0], answers[1], answers[2], answers[3]);
    println!("branch of the Lean rule: cases, of them accepted");
    for (b, [no, yes]) in &reached { println!("  {b}\t{}\t{yes}", no + yes) }
    println!("alarms of the checker: cases");
    for (a, c) in &alarms { println!("  {a}\t{c}") }
    println!("test: neither, only Rust, only Lean, both");
    for t in TESTS { if let Some(v) = both.get(t) { println!("  {t}\t{}\t{}\t{}\t{}", v[0], v[1], v[2], v[3]) } }
    println!("refused though the end check passes, by alarms: {strict:?}");
    println!("by design: {design:?}");
    println!("DIFFERENCES {}", differ.values().map(|d| d.0).sum::<usize>());
    for (d, (c, k)) in &differ { println!("  {c}\t{d}\t{k:?}") }
    Ok(())
}
