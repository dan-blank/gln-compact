//! Are two statements the same once equal definitions are written out? A theorem may cite another one if they are: Lean unfolds the definitions for that one check.
//! A merge needs more (the same names): `rw` and `simp` at the callers do not unfold. Not seen here: `irreducible`, computation other than equal definitions.
use crate::facts::Map;
use crate::line::Kind;
use crate::pack::{LevelRow, Pack, Term};
use std::collections::{HashMap, HashSet};

pub struct Conv<'a> {
    pub pack: &'a Pack,
    pub by_name: &'a Map<u32>,
    pub first: &'a [u32],
    pub done: HashMap<(u32, u32), bool>,
    /// Pairs of different definitions taken for one in the last question.
    pub unfolded: Vec<(u32, u32)>,
    /// The first difference found in the last question.
    pub why: String,
}

/// Which parameter of the one stands for which of the other. `open`: a new pair may be added.
struct Params { pairs: Vec<(u32, u32)>, open: bool }
impl Params {
    fn same(&mut self, a: u32, b: u32) -> bool {
        match self.pairs.iter().find(|p| p.0 == a || p.1 == b) {
            Some(&p) => p == (a, b),
            None => { if self.open { self.pairs.push((a, b)) } self.open }
        }
    }
}

impl Conv<'_> {
    pub fn statements(&mut self, a: u32, b: u32) -> bool {
        (self.unfolded, self.why) = (vec![], String::new());
        self.terms(self.pack.decl(a).ty, self.pack.decl(b).ty, &mut Params { pairs: vec![], open: true })
    }

    fn constants(&mut self, a: u32, b: u32) -> bool {
        let (a, b) = (self.first[a as usize], self.first[b as usize]);
        if a == b { return true }
        if let Some(&d) = self.done.get(&(a, b)) { if d { self.unfolded.push((a, b)) } return d }
        let (x, y) = (self.pack.decl(a), self.pack.decl(b));
        // asked again on the way: a merge has made a constant mention itself. Not the same; `circle` says why
        self.done.insert((a, b), false);
        let ok = x.levels.len() == y.levels.len() && matches!((x.kind, y.kind), (Kind::Def, Kind::Def) | (Kind::Theorem, Kind::Theorem)) && {
            let mut p = Params { pairs: x.levels.iter().copied().zip(y.levels.iter().copied()).collect(), open: false };
            // two proofs of the same are the same
            self.terms(x.ty, y.ty, &mut p) && (x.kind == Kind::Theorem || self.terms(x.values[0], y.values[0], &mut p))
        };
        self.done.insert((a, b), ok);
        if ok { self.unfolded.push((a, b)) } else if self.why.is_empty() {
            self.why = format!("{} ({}) is not {} ({})", self.pack.name(x.name), x.kind.text(), self.pack.name(y.name), y.kind.text());
        }
        ok
    }

    fn levels(&self, a: u32, b: u32, p: &mut Params) -> bool {
        match (self.pack.level(a), self.pack.level(b)) {
            (LevelRow::Zero, LevelRow::Zero) => true,
            (LevelRow::Succ(a), LevelRow::Succ(b)) => self.levels(a, b, p),
            (LevelRow::Max(a, c), LevelRow::Max(b, d)) | (LevelRow::Imax(a, c), LevelRow::Imax(b, d)) => self.levels(a, b, p) && self.levels(c, d, p),
            (LevelRow::Param(a), LevelRow::Param(b)) => p.same(a, b),
            _ => false,
        }
    }

    fn terms(&mut self, a: u32, b: u32, p: &mut Params) -> bool {
        let (mut seen, mut stack) = (HashSet::new(), vec![(a, b)]);
        while let Some((a, b)) = stack.pop() {
            if !seen.insert((a, b)) { continue }
            let id = |n: u32| self.by_name.get(&n).copied();
            let ok = match (self.pack.term(a), self.pack.term(b)) {
                (Term::App(a, c), Term::App(b, d)) | (Term::Lam(a, c), Term::Lam(b, d)) | (Term::Pi(a, c), Term::Pi(b, d)) => { stack.extend([(c, d), (a, b)]); true }
                (Term::Let(a, c, e), Term::Let(b, d, f)) => { stack.extend([(e, f), (c, d), (a, b)]); true }
                (Term::Var(a), Term::Var(b)) => a == b,
                (Term::Sort(a), Term::Sort(b)) => self.levels(a, b, p),
                (Term::Const(a, s, n), Term::Const(b, t, m)) => {
                    let (Some(a), Some(b)) = (id(a), id(b)) else { return false };
                    let (x, y) = (self.pack.list(s, n), self.pack.list(t, m));
                    self.constants(a, b) && n == m && x.iter().zip(y).all(|(&x, &y)| self.levels(x, y, p))
                }
                (Term::Proj(a, i, x), Term::Proj(b, j, y)) => { stack.push((x, y)); i == j && id(a).zip(id(b)).is_some_and(|(a, b)| self.constants(a, b)) }
                (Term::Nat(a), Term::Nat(b)) | (Term::Str(a), Term::Str(b)) => self.pack.string(a) == self.pack.string(b),
                (x, y) => {
                    if self.why.is_empty() {
                        let say = |t| match t { Term::Const(n, ..) => self.pack.name(n), Term::App(..) => "an application".into(), Term::Lam(..) => "a function".into(), _ => "another term".into() };
                        self.why = format!("{} against {}", say(x), say(y));
                    }
                    false
                }
            };
            if !ok { if self.why.is_empty() { self.why = "variables, universes or numbers differ".into() } return false }
        }
        true
    }
}
