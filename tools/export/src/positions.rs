//! Where a statement says something, by its terms: in a conclusion (`+`), in an assumption (`-`), or in a place that is not read (`?`).
//! An assumption of an assumption is a conclusion again, and what stands in the argument of a definition counts as that definition uses the argument.
//! `≠2` is the claim that a prime is odd: `-≠2` asks for an odd prime, `+≠2` gives one.
use crate::Res;
use crate::covers::{Known, Pair, Says};
use crate::line::Kind;
use crate::term::{Id, Lib, Node};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::fmt::Write as _;
use std::sync::Mutex;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum What { Odd, Const(u32), Param(u32) }
pub type Row = BTreeSet<(What, i8)>;

pub struct Rows<'a> { pub lib: &'a Lib<'a>, pub k: &'a Known, pub cites: &'a [u32], pub ends: &'a [u64], pub known: Mutex<HashMap<u32, Row>> }

struct Walk<'a, 'b> { rows: &'b Rows<'a>, p: Pair<'a, 'b>, params: Vec<Id>, primes: Vec<Id>, out: Row, open: Vec<u32>, seen: HashSet<(Id, i8)>, told: HashMap<Id, bool>, under: HashMap<(u32, Id), Id>, steps: u32 }

impl<'a> Rows<'a> {
    pub fn part(&self, k: usize) -> &[u32] { &self.cites[if k == 0 { 0 } else { self.ends[k - 1] as usize }..self.ends[k] as usize] }

    /// The places in the statement of a theorem, the value of a definition with what it asks for, the fields of a structure.
    pub fn row(&self, c: u32, open: &[u32]) -> Row {
        if let Some(r) = self.known.lock().unwrap().get(&c) { return r.clone(); }
        if open.contains(&c) || open.len() > 60 { return Row::new(); }
        let d = self.lib.pack.decl(c);
        let none = Default::default();
        let mut w = Walk { rows: self, p: Pair::new(self.lib, self.k, &none), params: vec![], primes: vec![], out: Row::new(), seen: HashSet::new(), told: HashMap::new(), under: HashMap::new(), steps: 20_000, open: open.iter().copied().chain([c]).collect() };
        let mut cited: Vec<u32> = self.part(2 * c as usize).to_vec();
        match d.kind {
            Kind::Inductive => for &x in self.lib.ctors.get(&c).into_iter().flatten() {
                cited.extend(self.part(2 * x as usize));
                let mut n = { let (mut t, mut n) = (w.p.t.statement(c), 0); while let Node::Pi(_, b) = w.p.t.node(t) { t = b; n += 1; } n };
                let mut t = w.p.t.statement(x);
                (w.params, w.primes) = (vec![], vec![]);
                while let Node::Pi(ty, b) = w.p.t.node(t) {
                    let l = w.p.t.local(ty);
                    if n > 0 { w.prime(ty); w.params.push(l); n -= 1; } else { w.walk(ty, 1, 0); }
                    t = w.p.t.put(b, l);
                }
            },
            // Data says nothing itself: what it asks for, and what it names.
            Kind::Def if !odd_value(self, c) => { let t = w.p.t.statement(c); w.walk(t, 1, 0); cited.extend(self.part(2 * c as usize + 1)); }
            Kind::Def if !d.values.is_empty() => {
                cited.extend(self.part(2 * c as usize + 1));
                let mut v = w.p.t.read(d.values[0]);
                while let Node::Lam(ty, b) = w.p.t.node(v) { w.walk(ty, -1, 0); let l = w.p.t.local(ty); w.params.push(l); v = w.p.t.put(b, l); }
                let ty = w.p.t.infer(v).map(|k| w.p.t.whnf(k));
                if ty.is_some_and(|k| matches!(w.p.t.node(k), Node::Sort(_))) { w.walk(v, 1, 0); }
            }
            _ => { let t = w.p.t.statement(c); w.walk(t, 1, 0); }
        }
        let mut r = w.out;
        let seen: HashSet<u32> = r.iter().filter_map(|x| if let What::Const(c) = x.0 { Some(c) } else { None }).collect();
        r.extend(cited.into_iter().filter(|x| *x != c && !seen.contains(x)).map(|x| (What::Const(x), 0)));
        self.known.lock().unwrap().insert(c, r.clone());
        r
    }
}

impl Walk<'_, '_> {
    fn prime(&mut self, ty: Id) -> bool {
        self.p.t.fuel = 4000;
        match self.p.says(ty) { Some(Says::Prime(x)) => { self.primes.push(x); true } _ => false }
    }

    fn walk(&mut self, t: Id, sign: i8, depth: u32) {
        // What is not reached counts as a place that is not read.
        if depth > 200 || self.steps == 0 { return; }
        self.steps -= 1;
        let t = self.p.t.head(t);
        if !self.seen.insert((t, sign)) { return; }
        if self.prime(t) { return; }
        if let Some(s) = self.p.says(t) {
            if let Says::Not(x, 2) | Says::AtLeast(x, 3) = s && self.primes.contains(&x) { self.out.insert((What::Odd, sign)); }
            return;
        }
        match self.p.t.node(t) {
            Node::Pi(ty, b) => {
                self.walk(ty, -sign, depth + 1);
                let l = self.under(depth, ty);
                let b = self.p.t.put(b, l);
                self.walk(b, sign, depth + 1);
            }
            Node::Lam(ty, b) => { let l = self.under(depth, ty); let b = self.p.t.put(b, l); self.walk(b, sign, depth + 1); }
            _ => {
                let (f, args) = self.p.t.spine(t);
                if let Some(k) = self.params.iter().position(|p| *p == f) { self.out.insert((What::Param(k as u32), sign)); }
                let Node::Const(c) = self.p.t.node(f) else { return };
                if c == u32::MAX { return; }
                self.out.insert((What::Const(c), sign));
                // Only arguments that say something: a proposition, a type, or a function to one.
                let telling: Vec<(usize, Id)> = args.iter().copied().enumerate().filter(|&(_, a)| self.tells(a)).collect();
                if telling.is_empty() { return; }
                let limit = [self.rows.k.eventually, self.rows.k.frequently].contains(&c);
                let of = if limit { Row::from([(What::Param(1), 1)]) } else { self.rows.row(c, &self.open) };
                for (k, a) in telling {
                    let at: Vec<i8> = [1, -1, 0].into_iter().filter(|s| of.contains(&(What::Param(k as u32), *s))).collect();
                    for s in if at.is_empty() { vec![0] } else { at } { self.walk(a, sign * s, depth + 1); }
                }
            }
        }
    }

    /// The variable of a binder: the same for the same type at the same depth, so that equal terms are met once.
    fn under(&mut self, depth: u32, ty: Id) -> Id {
        if let Some(&l) = self.under.get(&(depth, ty)) { return l; }
        let l = self.p.t.local(ty);
        self.under.insert((depth, ty), l);
        l
    }

    fn tells(&mut self, a: Id) -> bool {
        if let Some(&b) = self.told.get(&a) { return b; }
        let b = self.says_something(a);
        self.told.insert(a, b);
        b
    }

    fn says_something(&mut self, a: Id) -> bool {
        let a = self.p.t.head(a);
        if matches!(self.p.t.node(a), Node::Nat(_) | Node::Str(_)) { return false; }
        self.p.t.fuel = 4000;
        let Some(mut k) = self.p.t.infer(a) else { return false };
        for _ in 0..30 { k = self.p.t.whnf(k); let Node::Pi(ty, b) = self.p.t.node(k) else { break }; let l = self.p.t.local(ty); k = self.p.t.put(b, l); }
        matches!(self.p.t.node(k), Node::Sort(_))
    }
}

/// OUT: name, places in the statement, and for a theorem what its proof cites that may ask for an odd prime. `ours`: name in the text of a declaration
/// of the project; `changed`: definitions that say something else after the swap, both sides.
pub fn table(rows: &Rows, names: &[String], all: Vec<u32>, ours: &(dyn Fn(u32) -> Option<u32> + Sync), changed: &HashSet<u32>, parallel: &dyn Fn(&[u32]) -> Vec<Row>) -> Res<String> {
    let pack = rows.lib.pack;
    // Only what names a definition that changes, itself or through definitions: seen from who cites whom, before any term is read.
    let mut users: HashMap<u32, Vec<u32>> = HashMap::new();
    for &i in all.iter().filter(|i| pack.decl(**i).kind != Kind::Theorem) {
        let own = [2 * i as usize, 2 * i as usize + 1].into_iter().chain(rows.lib.ctors.get(&i).into_iter().flatten().map(|&x| 2 * x as usize));
        for &c in own.flat_map(|k| rows.part(k)) { users.entry(c).or_default().push(i); }
    }
    let (mut near, mut q) = (changed.clone(), changed.iter().copied().collect::<Vec<_>>());
    while let Some(x) = q.pop() { for &u in users.get(&x).into_iter().flatten() { if near.insert(u) { q.push(u); } } }
    let all: Vec<u32> = all.into_iter().filter(|i| near.contains(i) || pack.decl(*i).kind == Kind::Theorem && rows.part(2 * *i as usize).iter().any(|c| near.contains(c))).collect();
    eprintln!("near a definition that changes: {}", all.len());
    let read = parallel(&all);
    eprintln!("places read");
    let mut of: HashMap<u32, Row> = all.iter().copied().zip(read).collect();
    let consts = |r: &Row| r.iter().filter_map(|x| if let What::Const(c) = x.0 { Some(c) } else { None }).collect::<Vec<_>>();
    // Upwards from a start through all that names it.
    let up = |of: &HashMap<u32, Row>, start: HashSet<u32>| -> HashSet<u32> {
        let mut users: HashMap<u32, Vec<u32>> = HashMap::new();
        for (&i, r) in of { if pack.decl(i).kind != Kind::Theorem { for c in consts(r) { users.entry(c).or_default().push(i); } } }
        let (mut o, mut q) = (start.clone(), start.into_iter().collect::<Vec<_>>());
        while let Some(x) = q.pop() { for &u in users.get(&x).into_iter().flatten() { if o.insert(u) { q.push(u); } } }
        o
    };
    let moved = up(&of, changed.clone());
    let touched: Vec<u32> = all.iter().copied().filter(|i| pack.decl(*i).kind == Kind::Theorem && consts(&of[i]).iter().any(|c| moved.contains(c))).collect();
    // What the proofs cite; what Lean made for a declaration counts as part of it.
    let cited: Vec<Vec<u32>> = touched.iter().map(|&i| {
        let (mut q, mut seen, mut o) = (vec![i], HashSet::from([i]), vec![]);
        while let Some(x) = q.pop() {
            for &d in rows.part(2 * x as usize + 1).iter().chain(if x == i { &[][..] } else { rows.part(2 * x as usize) }) {
                if !seen.insert(d) { continue; }
                match ours(d) { Some(p) if p != d && pack.decl(d).kind != Kind::Ctor => q.push(d), _ => o.push(d) }
            }
        }
        o
    }).collect();
    let mut more: Vec<u32> = cited.iter().flatten().copied().collect::<HashSet<_>>().into_iter().filter(|c| !of.contains_key(c)).collect();
    more.sort();
    of.extend(more.iter().copied().zip(parallel(&more)));
    let odd = up(&of, of.iter().filter(|x| x.1.iter().any(|y| y.0 == What::Odd)).map(|x| *x.0).collect());
    let tells = |r: &Row| r.iter().any(|x| match x.0 { What::Odd => true, What::Const(c) => odd.contains(&c) || moved.contains(&c), _ => false });
    // Definitions and structures say `≠2` as their meaning; only what a proof applies asks for it.
    let applied = |c: &u32| matches!(pack.decl(*c).kind, Kind::Theorem) && tells(&of[c]) || pack.decl(*c).kind == Kind::Def && of[c].contains(&(What::Odd, -1)) && !odd_value(rows, *c);
    let mut s = String::new();
    let cites: HashMap<u32, &Vec<u32>> = touched.iter().copied().zip(&cited).collect();
    let mut keys: Vec<u32> = of.iter().filter(|x| tells(x.1)).map(|x| *x.0).collect();
    keys.sort();
    for i in keys {
        let places = of[&i].iter().filter_map(|&(w, n)| {
            let w = match w { What::Odd => "≠2", What::Const(c) if odd.contains(&c) || moved.contains(&c) => &names[c as usize], _ => return None };
            Some(format!("{}{w}", ["-", "?", "+"][(n + 1) as usize]))
        }).collect::<Vec<_>>().join(" ");
        let mut proof: Vec<&str> = cites.get(&i).into_iter().flat_map(|v| v.iter()).filter(|c| applied(c)).map(|c| names[*c as usize].as_str()).collect();
        proof.sort();
        writeln!(s, "{}\t{places}\t{}", names[i as usize], proof.join(" "))?;
    }
    Ok(s)
}

/// Is the value of this definition a proposition or a type?
fn odd_value(rows: &Rows, c: u32) -> bool {
    let none = Default::default();
    let mut p = Pair::new(rows.lib, rows.k, &none);
    p.t.fuel = 4000;
    let mut t = p.t.statement(c);
    while let Node::Pi(ty, b) = p.t.node(t) { let l = p.t.local(ty); t = p.t.put(b, l); }
    let t = p.t.whnf(t);
    matches!(p.t.node(t), Node::Sort(_))
}
