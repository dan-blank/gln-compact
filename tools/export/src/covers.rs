//! `covers A B`: can A stand wherever B is used? A's assumptions are holes; B's are given. The conclusion is matched first, then each assumption of A
//! needs one of B's, a field of one of B's structures, or a known easy step on natural numbers.
use crate::line::Kind;
use crate::term::{Id, Lib, Node, Terms};
use std::collections::{HashMap, HashSet};

#[derive(Clone, PartialEq, Debug)]
pub enum Verdict { Yes, No, Open }

pub struct Answer { pub verdict: Verdict, pub reason: String, pub notes: Vec<String> }

/// Rows of the few constants that the easy steps know.
pub struct Known { pub and: u32, pub or: u32, pub exists: u32, pub eventually: u32, pub frequently: u32, pub inv: u32, pub pow: u32, pub cast: u32, pub div: u32, pub real: u32, pub le: u32, pub lt: u32, pub ge: u32, pub gt: u32, pub ne: u32, pub eq: u32, pub not: u32, pub prime: u32, pub fact: u32, pub odd: u32, pub of_nat: u32 }

/// For a changed definition A' of B': does A' give B', does B' give A'. What is not listed says the same.
pub type Dirs = HashMap<u32, (bool, bool)>;

const FUEL: u32 = 60_000;
const TRIES: u32 = 400;

pub struct Pair<'a, 'b> { pub t: Terms<'a>, k: &'b Known, dirs: &'b Dirs, why: Option<(bool, String)>, given: Vec<Id>, is_prop: Vec<bool>, chosen: Vec<Option<usize>>, tries: u32, deep: Option<Vec<(Id, Id)>>, inner: Vec<Id> }

/// What a statement on a natural number says of it.
pub enum Says { AtLeast(Id, u64), Not(Id, u64), Prime(Id), Odd(Id) }

impl<'a, 'b> Pair<'a, 'b> {
    pub fn new(lib: &'a Lib<'a>, k: &'b Known, dirs: &'b Dirs) -> Self {
        Pair { t: Terms::new(lib), k, dirs, why: None, given: vec![], is_prop: vec![], chosen: vec![], tries: TRIES, deep: None, inner: vec![] }
    }

    fn number(&mut self, x: Id) -> Option<u64> {
        let x = self.t.head(x);
        let (f, args) = self.t.spine(x);
        match self.t.node(f) {
            Node::Nat(s) => String::from_utf8_lossy(self.t.lib.pack.string(s)).parse().ok(),
            Node::Const(c) if c == self.k.of_nat && args.len() == 3 => self.number(args[1]),
            _ => None,
        }
    }

    pub fn says(&mut self, ty: Id) -> Option<Says> {
        let k = self.k;
        let ty = self.t.full(ty);
        let (f, args) = self.t.spine(ty);
        let Node::Const(c) = self.t.node(f) else { return None };
        let n = args.len();
        if c == k.fact && n == 1 { return self.says(args[0]); }
        if c == k.prime && n == 1 { return Some(Says::Prime(args[0])); }
        if c == k.odd && n == 3 { return Some(Says::Odd(args[2])); }
        if c == k.not && n == 1 {
            let (f, a) = self.t.spine(args[0]);
            if self.t.node(f) != Node::Const(k.eq) || a.len() != 3 { return None; }
            return self.unequal(a[1], a[2]);
        }
        if c == k.ne && n == 3 { return self.unequal(args[1], args[2]); }
        if n != 4 { return None; }
        let (low, high, more) = if c == k.le { (args[2], args[3], 0) } else if c == k.lt { (args[2], args[3], 1) } else if c == k.ge { (args[3], args[2], 0) } else if c == k.gt { (args[3], args[2], 1) } else { return None };
        self.number(low).map(|b| Says::AtLeast(high, b + more))
    }

    fn unequal(&mut self, a: Id, b: Id) -> Option<Says> {
        if let Some(n) = self.number(b) { return Some(Says::Not(a, n)); }
        self.number(a).map(|n| Says::Not(b, n))
    }

    /// The easy step: `p` is prime and not 2, so at least 3, and so on.
    fn step(&mut self, want: Id, also: Option<Id>) -> bool {
        let Some(w) = self.says(want) else { return false };
        let (x, need) = match w { Says::AtLeast(x, n) => (x, n), Says::Not(x, n) => (x, n + 1), Says::Prime(_) | Says::Odd(_) => return false };
        let given = self.fields();
        let (mut low, mut not, mut odd) = (0, vec![], false);
        for ty in given.into_iter().map(|x| x.1).chain(also).chain(self.inner.clone()) {
            let y = match self.says(ty) { Some(Says::AtLeast(y, _) | Says::Not(y, _) | Says::Prime(y) | Says::Odd(y)) => y, None => continue };
            if self.t.has_hole(x) || !self.t.unify(x, y) { continue; }
            match self.says(ty) { Some(Says::AtLeast(_, n)) => low = low.max(n), Some(Says::Not(_, n)) => not.push(n), Some(Says::Prime(_)) => low = low.max(2), Some(Says::Odd(_)) => odd = true, None => {} }
        }
        for _ in 0..4 { if not.contains(&low) || odd && low % 2 == 0 { low += 1; } }
        low >= need
    }

    /// `x ≤ p⁻ᵏ`: x, p and k; `true` for `<`. 1 is k = 0.
    fn bound(&mut self, ty: Id) -> Option<(Id, Option<Id>, u64, bool)> {
        let k = self.k;
        let ty = self.t.full(ty);
        let (f, a) = self.t.spine(ty);
        let Node::Const(c) = self.t.node(f) else { return None };
        if a.len() != 4 || c != k.le && c != k.lt { return None; }
        let (r, _) = self.t.spine(a[0]);
        if self.t.node(r) != Node::Const(k.real) { return None; }
        let (p, n) = self.power(a[3])?;
        Some((a[2], p, n, c == k.lt))
    }

    fn power(&mut self, x: Id) -> Option<(Option<Id>, u64)> {
        let k = self.k;
        if self.number(x) == Some(1) { return Some((None, 0)); }
        let (f, a) = self.t.spine(x);
        let Node::Const(c) = self.t.node(f) else { return None };
        if c == k.div && a.len() == 6 && self.number(a[4]) == Some(1) { return self.turned(a[5]); }
        if c == k.pow && a.len() == 6 { let (p, n) = self.power(a[4])?; return Some((p, n * self.number(a[5])?)); }
        if c == k.inv && a.len() == 3 { return self.turned(a[2]); }
        None
    }

    fn turned(&mut self, x: Id) -> Option<(Option<Id>, u64)> {
        let (f, a) = self.t.spine(x);
        let Node::Const(c) = self.t.node(f) else { return None };
        if c == self.k.cast && a.len() == 3 { return Some((Some(a[2]), 1)); }
        if c == self.k.pow && a.len() == 6 { let (p, n) = self.turned(a[4])?; return Some((p, n * self.number(a[5])?)); }
        None
    }

    /// The first definition in `t` that says something else in A's world.
    fn changed(&self, t: Id) -> Option<u32> {
        let (mut todo, mut seen) = (vec![t], HashSet::new());
        while let Some(t) = todo.pop() {
            if !seen.insert(t) { continue; }
            match self.t.node(t) {
                Node::App(a, b) | Node::Lam(a, b) | Node::Pi(a, b) => todo.extend([a, b]),
                Node::Proj(_, _, a) => todo.push(a),
                // A structure that asks for less is judged where it is assumed or claimed, not where it is only named.
                Node::Const(c) if self.dirs.contains_key(&c) && !self.t.lib.ctors.contains_key(&c) => return Some(c),
                _ => {}
            }
        }
        None
    }

    /// Does `s` give `t` by going into both alike? `ours`: `s` is A's, `t` B's; else the other way round. Fills holes.
    fn gives(&mut self, s: Id, t: Id, ours: bool) -> bool {
        let mark = self.t.mark();
        let ok = self.inside(s, t, ours);
        if !ok { self.t.undo(mark); }
        ok
    }

    fn inside(&mut self, s: Id, t: Id, ours: bool) -> bool {
        let (s, t) = (self.t.head(s), self.t.head(t));
        if s == t && self.dirs.is_empty() { return true; }
        let ((f, a), (g, b)) = (self.t.spine(s), self.t.spine(t));
        match (self.t.node(f), self.t.node(g)) {
            (Node::Pi(a, b), Node::Pi(c, d)) => {
                if !self.gives(c, a, !ours) { return false; }
                let x = self.t.local(c);
                let (b, d) = (self.t.put(b, x), self.t.put(d, x));
                self.inner.push(c);
                let ok = self.gives(b, d, ours);
                self.inner.pop();
                return ok;
            }
            (Node::Const(c), Node::Const(d)) if c == d && a.len() == b.len() => {
                if let Some(&(up, down)) = self.dirs.get(&c) {
                    let same = a.iter().zip(&b).all(|(&x, &y)| self.t.unify(x, y));
                    let ok = if ours { up } else { down };
                    if same && !ok {
                        let n = self.t.lib.pack.name(self.t.lib.pack.decl(c).name);
                        self.why = Some((!(up || down), format!("through {n}, which {}", if up || down { if ours { "claims less now" } else { "asks for more now" } } else { "says something else now" })));
                    }
                    return same && ok;
                }
                let k = self.k;
                if (c == k.and || c == k.or) && a.len() == 2 { return self.gives(a[0], b[0], ours) && self.gives(a[1], b[1], ours); }
                let body = if c == k.exists && a.len() == 2 { 1 } else if (c == k.eventually || c == k.frequently) && a.len() == 3 { 1 } else { 0 };
                if body == 1 && let (Node::Lam(ty, p), Node::Lam(_, q)) = (self.t.node(a[1]), self.t.node(b[1])) {
                    if !self.gives(a[0], b[0], ours) || a.len() == 3 && !self.t.unify(a[2], b[2]) { return false; }
                    let x = self.t.local(ty);
                    let (p, q) = (self.t.put(p, x), self.t.put(q, x));
                    return self.gives(p, q, ours);
                }
            }
            _ => {}
        }
        if self.t.unify(s, t) {
            let Some(c) = self.changed(s) else { return true };
            let n = self.t.lib.pack.name(self.t.lib.pack.decl(c).name);
            self.why = Some((true, format!("rests on {n}, which says something else now")));
            return false;
        }
        if let (Some((x, p, m, less)), Some((y, q, n, strict))) = (self.bound(s), self.bound(t)) {
            let far = m > n || m == n && (less || !strict);
            return far && (p.is_none() || q.is_none() || self.t.unify(p.unwrap(), q.unwrap())) && self.t.unify(x, y);
        }
        self.says(s).is_some() && self.step(t, Some(s))
    }

    /// B's assumptions and what is inside its structures, as pairs of value and type.
    fn fields(&mut self) -> Vec<(Id, Id)> {
        if let Some(d) = &self.deep { return d.clone(); }
        let mut all: Vec<(Id, Id)> = (0..self.given.len()).map(|j| { let g = self.given[j]; (self.t.mk(Node::Local(j as u32)), g) }).collect();
        let (mut k, mut depth) = (0, vec![0; all.len()]);
        while k < all.len() && all.len() < 400 {
            let ((v, ty), d) = (all[k], depth[k]);
            k += 1;
            if d >= 6 { continue; }
            let (f, _) = self.t.spine(ty);
            let Node::Const(c) = self.t.node(f) else { continue };
            let Some([ctor]) = self.t.lib.ctors.get(&c).map(|x| &x[..]) else { continue };
            let count = { let (mut s, mut n) = (self.t.statement(*ctor), 0u32); while let Node::Pi(_, b) = self.t.node(s) { s = b; n += 1; } let (_, p) = self.t.spine(ty); n.saturating_sub(p.len() as u32) };
            for i in 0..count.min(60) {
                self.t.fuel = self.t.fuel.max(FUEL / 12);
                let x = self.t.mk(Node::Proj(c, i, v));
                let Some(ty) = self.t.infer(x) else { break };
                let ty = self.t.head(ty);
                if all.iter().any(|a| a.1 == ty) { continue; }
                all.push((x, ty));
                depth.push(d + 1);
            }
        }
        self.deep = Some(all.clone());
        all
    }

    /// Finds a partner for each open assumption; `miss`: goes on without one and notes it.
    fn search(&mut self, open: &[usize], miss: &mut Option<Vec<usize>>) -> bool {
        let Some((&i, rest)) = open.split_first() else { return true };
        if self.tries == 0 { return false; }
        self.tries -= 1;
        if self.t.values[i].is_some() && !self.is_prop[i] { return self.search(rest, miss); }
        let want = self.t.types[i];
        let n = self.given.len();
        let shift = n as i64 - self.t.types.len() as i64;
        let mut order: Vec<usize> = (0..n).collect();
        order.sort_by_key(|&j| { let d = j as i64 - i as i64; d.abs().min((d - shift).abs()) });
        for j in order {
            let mark = self.t.mark();
            if self.gives(self.given[j], want, false) {
                if self.t.values[i].is_none() { let x = self.t.mk(Node::Local(j as u32)); self.t.fill(i as u32, x); }
                self.chosen[i] = Some(j);
                if self.search(rest, miss) { return true; }
                self.chosen[i] = None;
            }
            self.t.undo(mark);
        }
        let (name, _) = self.t.spine(want);
        for (x, ty) in self.fields().into_iter().skip(n) {
            // A field fits only under the same first name: there are many of them.
            if self.t.spine(ty).0 != name { continue; }
            let mark = self.t.mark();
            if self.gives(ty, want, false) {
                if self.t.values[i].is_none() { self.t.fill(i as u32, x); }
                if self.search(rest, miss) { return true; }
            }
            self.t.undo(mark);
        }
        if self.is_prop[i] && self.step(want, None) { return self.search(rest, miss); }
        if let Some(m) = miss { m.push(i); return self.search(rest, miss); }
        false
    }
}

fn answer(verdict: Verdict, reason: String, notes: Vec<String>) -> Answer { Answer { verdict, reason, notes } }

pub fn covers(lib: &Lib, k: &Known, dirs: &Dirs, a: u32, b: u32) -> Answer {
    let mut t = Terms::new(lib);
    t.fuel = FUEL;
    let (mut ca, mut cb) = (t.statement(a), t.statement(b));
    if ca == cb && dirs.is_empty() { return answer(Verdict::Yes, "same statement".into(), vec![]); }
    let (mut ends_a, mut ends_b) = (vec![ca], vec![cb]);
    while let Node::Pi(ty, body) = t.node(cb) { let x = t.local(ty); cb = t.put(body, x); ends_b.push(cb); }
    let given = t.locals.clone();
    t.outer = given.len() as u32;
    while let Node::Pi(ty, body) = t.node(ca) { let x = t.hole(ty); ca = t.put(body, x); ends_a.push(ca); }
    let mut p = Pair { t, k, dirs, why: None, given, is_prop: vec![], chosen: vec![], tries: TRIES, deep: None, inner: vec![] };
    let mut found = None;
    for back in 0..=3 {
        let (Some(x), Some(y)) = (ends_a.len().checked_sub(1 + back), ends_b.len().checked_sub(1 + back)) else { break };
        p.t.fuel = if dirs.is_empty() { 7 * FUEL } else { FUEL };
        if p.gives(ends_a[x], ends_b[y], true) { found = Some((x, y)); break; }
        if back > 0 { continue; }
        if p.t.fuel == 0 { return answer(Verdict::Open, format!("the conclusions need too much opening: {} | {}", p.t.show(ca, 3), p.t.show(cb, 3)), vec![]); }
        if let Some((open, w)) = p.why.clone() { return answer(if open { Verdict::Open } else { Verdict::No }, format!("conclusion {w}"), vec![]); }
    }
    let Some((x, y)) = found else {
        p.t.fuel = FUEL;
        p.gives(ca, cb, true);
        let near = p.t.last.map_or(String::new(), |(s, u)| format!(" (at {} | {})", p.t.show(s, 3), p.t.show(u, 3)));
        return answer(Verdict::No, format!("concludes something else{near}: {}, asked for: {}", p.t.show(ca, 4), p.t.show(cb, 4)), vec![]);
    };
    p.why = None;
    p.given.truncate(y);
    p.t.types.truncate(x);
    p.t.values.truncate(x);
    p.chosen = vec![None; x];
    for i in 0..x { p.t.fuel = FUEL; let ty = p.t.types[i]; let q = p.t.is_prop(ty); p.is_prop.push(q); }
    // What the conclusion has filled in must have the right type; this fills more holes.
    for i in 0..x {
        let Some(v) = p.t.values[i] else { continue };
        if p.is_prop[i] { continue; }
        p.t.fuel = FUEL;
        let ty = p.t.types[i];
        if let Some(have) = p.t.infer(v) && !p.t.unify(ty, have) {
            return answer(Verdict::Open, format!("a value of another type: {}, wanted {}", p.t.show(have, 3), p.t.show(ty, 3)), vec![]);
        }
    }
    let mut open: Vec<usize> = (0..x).filter(|&i| p.is_prop[i]).collect();
    open.extend((0..x).filter(|&i| !p.is_prop[i]));
    p.t.fuel = 4 * FUEL;
    let mark = p.t.mark();
    let mut missing = vec![];
    if !p.search(&open, &mut None) {
        p.t.undo(mark);
        (p.tries, p.t.fuel) = (TRIES, 4 * FUEL);
        let mut m = Some(vec![]);
        let done = p.search(&open, &mut m);
        missing = m.unwrap_or_default();
        if !done || p.t.fuel == 0 { return answer(Verdict::Open, "too many ways to match".into(), vec![]); }
    }
    let mut notes = vec![];
    let order: Vec<usize> = p.chosen.iter().flatten().copied().collect();
    if order.windows(2).any(|w| w[0] >= w[1]) { notes.push("other order".into()); }
    if x != y { notes.push(format!("{x} inputs, was {y}")); }
    let (la, lb) = (lib.pack.decl(a).levels.len(), lib.pack.decl(b).levels.len());
    if la < lb { notes.push(format!("{la} universe levels, was {lb}")); }
    p.t.opened.sort();
    p.t.opened.dedup();
    if !p.t.opened.is_empty() {
        let names: Vec<String> = p.t.opened.iter().filter(|&&c| c != 0).take(4).map(|&c| lib.pack.name(lib.pack.decl(c).name)).collect();
        notes.push(format!("opens {}", names.join(", ")));
    }
    let hard: Vec<usize> = missing.iter().copied().filter(|&i| p.is_prop[i]).collect();
    if !hard.is_empty() {
        // B has it, but about a definition that says something else now.
        for &i in &hard {
            for j in 0..p.given.len() {
                (p.why, p.t.fuel) = (None, FUEL / 12);
                let (want, have) = (p.t.types[i], p.given[j]);
                let mark = p.t.mark();
                let near = p.t.unify(want, have);
                p.t.undo(mark);
                if near && !p.gives(have, want, false) && let Some((open, w)) = p.why.clone() { return answer(if open { Verdict::Open } else { Verdict::No }, format!("assumption {w}"), notes); }
            }
        }
        let r: Vec<String> = hard.iter().take(3).map(|&i| { let ty = p.t.types[i]; p.t.show(ty, 5) }).collect();
        // The assumptions of B that nobody took: likely the partner.
        let left: Vec<usize> = (0..p.given.len()).filter(|j| !p.chosen.contains(&Some(*j))).collect();
        let mut l = vec![];
        for j in left { p.t.fuel = FUEL; let ty = p.given[j]; if p.t.is_prop(ty) && l.len() < 3 { l.push(p.t.show(ty, 5)); } }
        return answer(Verdict::No, format!("asks for more: {} | not used of B: {}", r.join("; "), l.join("; ")), notes);
    }
    if let Some(&i) = missing.first() {
        let ty = p.t.types[i];
        return answer(Verdict::Open, format!("needs a value or instance that B does not show: {}", p.t.show(ty, 4)), notes);
    }
    answer(Verdict::Yes, String::new(), notes)
}

/// Two definitions or structures after renaming: `None` if they are the same, else whether A's gives B's and B's gives A's, and where they part.
pub fn compare(lib: &Lib, k: &Known, dirs: &Dirs, a: u32, b: u32) -> Option<((bool, bool), String)> {
    let (x, y) = (lib.pack.decl(a), lib.pack.decl(b));
    let other = |w: &str| Some(((false, false), w.to_string()));
    let mut t = Terms::new(lib);
    t.fuel = 4 * FUEL;
    let (s, u) = (t.statement(a), t.statement(b));
    if x.kind != y.kind { return other("another kind"); }
    if !t.unify(s, u) { return other("another type"); }
    if x.kind == Kind::Inductive {
        let none = vec![];
        let (cs, ds) = (lib.ctors.get(&a).unwrap_or(&none), lib.ctors.get(&b).unwrap_or(&none));
        if cs.len() != ds.len() { return other("another number of constructors"); }
        let turned: Dirs = dirs.iter().map(|(&d, &(up, down))| (d, (down, up))).collect();
        let (mut up, mut down, mut why) = (true, true, String::new());
        for (&c, &d) in cs.iter().zip(ds) {
            let (there, back) = (covers(lib, k, dirs, c, d), covers(lib, k, &turned, d, c));
            if there.verdict != Verdict::Yes { down = false; why += &there.reason; }
            if back.verdict != Verdict::Yes { up = false; why += &back.reason; }
        }
        return if up && down { None } else { Some(((up, down), why)) };
    }
    if x.kind != Kind::Def { return None; }
    let (mut v, mut w) = (t.read(x.values[0]), t.read(y.values[0]));
    while let (Node::Lam(ty, c), Node::Lam(_, d)) = (t.node(v), t.node(w)) { let z = t.local(ty); (v, w) = (t.put(c, z), t.put(d, z)); }
    let given = t.locals.clone();
    t.outer = given.len() as u32;
    let prop = t.infer(v).is_some_and(|ty| { let ty = t.head(ty); t.node(ty) == Node::Sort(true) });
    let mut p = Pair { t, k, dirs, why: None, given, is_prop: vec![], chosen: vec![], tries: TRIES, deep: None, inner: vec![] };
    p.t.fuel = 4 * FUEL;
    if prop {
        let up = p.gives(v, w, true);
        p.t.fuel = 4 * FUEL;
        let down = p.gives(w, v, false);
        if up && down { return None; }
        let near = p.why.clone().map(|x| x.1).or(p.t.last.map(|(s, u)| format!("{} | {}", p.t.show(s, 3), p.t.show(u, 3)))).unwrap_or_default();
        return Some(((up, down), near));
    }
    if p.t.unify(v, w) { return p.changed(v).map(|c| ((false, false), format!("rests on {}", lib.pack.name(lib.pack.decl(c).name)))); }
    let near = p.t.last.map_or(String::new(), |(s, u)| format!("{} | {}", p.t.show(s, 3), p.t.show(u, 3)));
    Some(((false, false), if p.t.fuel == 0 { "too much to open".into() } else { format!("another value: {near}") }))
}

#[cfg(test)]
#[path = "covers_test.rs"]
mod covers_test;
