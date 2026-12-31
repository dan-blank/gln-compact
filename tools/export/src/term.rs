//! A small reader of Lean's terms: enough reduction, typing and matching with holes to compare two statements. Universe levels are not compared:
//! a sort is `Prop` or not. A definition may be opened, a theorem never; two proofs of the same place are the same.
use crate::line::Kind;
use crate::pack::{LevelRow, Pack, Term};
use std::collections::{HashMap, HashSet};

pub type Id = u32;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Node {
    App(Id, Id),
    Lam(Id, Id),
    Pi(Id, Id),
    Var(u32),
    /// `true`: `Prop`.
    Sort(bool),
    /// Row of the constant in the export, after renaming.
    Const(u32),
    /// Row of the structure, field.
    Proj(u32, u32, Id),
    Nat(u32),
    Str(u32),
    /// An assumption of B, or a variable met on the way under a binder.
    Local(u32),
    /// An assumption of A: a hole.
    Hole(u32),
}
use Node::*;

pub struct Lib<'a> {
    pub pack: &'a Pack,
    /// Name to row.
    pub row: HashMap<u32, u32>,
    /// The allowed renamings: row to row.
    pub rename: HashMap<u32, u32>,
    /// Constructor rows of an inductive type.
    pub ctors: HashMap<u32, Vec<u32>>,
}

pub struct Terms<'a> {
    pub lib: &'a Lib<'a>,
    nodes: Vec<Node>,
    ids: HashMap<Node, Id>,
    /// Variables not bound inside: 0 is none; and whether a hole or a local is inside.
    loose: Vec<u32>,
    holes: Vec<bool>,
    read: HashMap<u32, Id>,
    pub locals: Vec<Id>,
    pub types: Vec<Id>,
    pub values: Vec<Option<Id>>,
    trail: Vec<u32>,
    /// Locals below this one may stand in a hole.
    pub outer: u32,
    pub fuel: u32,
    same: HashSet<(Id, Id)>,
    other: HashSet<(Id, Id)>,
    kinds: HashMap<Id, Option<Id>>,
    pub opened: Vec<u32>,
    /// The last two terms that did not fit.
    pub last: Option<(Id, Id)>,
}

impl<'a> Terms<'a> {
    pub fn new(lib: &'a Lib<'a>) -> Self {
        Terms {
            lib, nodes: vec![], ids: HashMap::new(), loose: vec![], holes: vec![], read: HashMap::new(), locals: vec![], types: vec![], values: vec![], trail: vec![],
            outer: 0, fuel: 0, same: HashSet::new(), other: HashSet::new(), kinds: HashMap::new(), opened: vec![], last: None,
        }
    }

    pub fn node(&self, t: Id) -> Node { self.nodes[t as usize] }

    pub fn has_hole(&self, t: Id) -> bool { self.holes[t as usize] }

    pub fn mk(&mut self, n: Node) -> Id {
        if let Some(&i) = self.ids.get(&n) { return i; }
        let l = |s: &Self, t: Id| s.loose[t as usize];
        let (loose, hole) = match n {
            App(a, b) => (l(self, a).max(l(self, b)), self.has_hole(a) || self.has_hole(b)),
            Lam(a, b) | Pi(a, b) => (l(self, a).max(l(self, b).saturating_sub(1)), self.has_hole(a) || self.has_hole(b)),
            Var(i) => (i + 1, false),
            Proj(_, _, a) => (l(self, a), self.has_hole(a)),
            Hole(_) => (0, true),
            _ => (0, false),
        };
        let i = self.nodes.len() as Id;
        self.nodes.push(n);
        self.loose.push(loose);
        self.holes.push(hole);
        self.ids.insert(n, i);
        i
    }

    pub fn constant(&self, name: u32) -> Option<u32> {
        let r = *self.lib.row.get(&name)?;
        Some(self.lib.rename.get(&r).copied().unwrap_or(r))
    }

    /// A term of the export, with the renamings done.
    pub fn read(&mut self, id: u32) -> Id {
        if let Some(&t) = self.read.get(&id) { return t; }
        let p = self.lib.pack;
        let n = match p.term(id) {
            Term::App(a, b) => App(self.read(a), self.read(b)),
            Term::Lam(a, b) => Lam(self.read(a), self.read(b)),
            Term::Pi(a, b) => Pi(self.read(a), self.read(b)),
            Term::Let(a, v, b) => { let f = (self.read(a), self.read(b)); let f = self.mk(Lam(f.0, f.1)); App(f, self.read(v)) }
            Term::Var(i) => Var(i),
            Term::Sort(l) => Sort(matches!(p.level(l), LevelRow::Zero)),
            Term::Const(name, _, _) => Const(self.constant(name).unwrap_or(u32::MAX)),
            Term::Proj(s, i, a) => { let a = self.read(a); Proj(self.constant(s).unwrap_or(u32::MAX), i, a) }
            Term::Nat(s) => Nat(s),
            Term::Str(s) => Str(s),
        };
        let t = self.mk(n);
        self.read.insert(id, t);
        t
    }

    pub fn statement(&mut self, row: u32) -> Id { let ty = self.lib.pack.decl(row).ty; self.read(ty) }

    pub fn local(&mut self, ty: Id) -> Id { self.locals.push(ty); let n = self.locals.len() as u32 - 1; self.mk(Local(n)) }

    pub fn hole(&mut self, ty: Id) -> Id { self.types.push(ty); self.values.push(None); let n = self.types.len() as u32 - 1; self.mk(Hole(n)) }

    /// Puts `v` for the outermost loose variable of `t`.
    pub fn put(&mut self, t: Id, v: Id) -> Id {
        fn go(s: &mut Terms, t: Id, d: u32, v: Id, memo: &mut HashMap<(Id, u32), Id>) -> Id {
            if s.loose[t as usize] <= d { return t; }
            if let Some(&r) = memo.get(&(t, d)) { return r; }
            let n = match s.node(t) {
                App(a, b) => App(go(s, a, d, v, memo), go(s, b, d, v, memo)),
                Lam(a, b) => Lam(go(s, a, d, v, memo), go(s, b, d + 1, v, memo)),
                Pi(a, b) => Pi(go(s, a, d, v, memo), go(s, b, d + 1, v, memo)),
                Proj(c, i, a) => Proj(c, i, go(s, a, d, v, memo)),
                Var(i) if i == d => { let r = s.lift(v, 0, d); memo.insert((t, d), r); return r; }
                Var(i) => Var(i - 1),
                n => n,
            };
            let r = s.mk(n);
            memo.insert((t, d), r);
            r
        }
        go(self, t, 0, v, &mut HashMap::new())
    }

    fn lift(&mut self, t: Id, d: u32, by: u32) -> Id {
        if by == 0 || self.loose[t as usize] <= d { return t; }
        let n = match self.node(t) {
            App(a, b) => App(self.lift(a, d, by), self.lift(b, d, by)),
            Lam(a, b) => Lam(self.lift(a, d, by), self.lift(b, d + 1, by)),
            Pi(a, b) => Pi(self.lift(a, d, by), self.lift(b, d + 1, by)),
            Proj(c, i, a) => Proj(c, i, self.lift(a, d, by)),
            Var(i) => Var(i + by),
            n => n,
        };
        self.mk(n)
    }

    /// Fills the holes that have a value.
    pub fn full(&mut self, t: Id) -> Id {
        fn go(s: &mut Terms, t: Id, memo: &mut HashMap<Id, Id>) -> Id {
            if !s.has_hole(t) { return t; }
            if let Some(&r) = memo.get(&t) { return r; }
            let n = match s.node(t) {
                App(a, b) => App(go(s, a, memo), go(s, b, memo)),
                Lam(a, b) => Lam(go(s, a, memo), go(s, b, memo)),
                Pi(a, b) => Pi(go(s, a, memo), go(s, b, memo)),
                Proj(c, i, a) => Proj(c, i, go(s, a, memo)),
                Hole(h) => match s.values[h as usize] { Some(v) => { let r = go(s, v, memo); memo.insert(t, r); return r; } None => Hole(h) },
                n => n,
            };
            let r = s.mk(n);
            memo.insert(t, r);
            r
        }
        go(self, t, &mut HashMap::new())
    }

    pub fn spine(&self, mut t: Id) -> (Id, Vec<Id>) {
        let mut args = vec![];
        while let App(f, a) = self.node(t) { args.push(a); t = f; }
        args.reverse();
        (t, args)
    }

    fn apply(&mut self, mut f: Id, args: &[Id]) -> Id { for &a in args { f = self.mk(App(f, a)); } f }

    /// Head form without opening a definition.
    pub fn head(&mut self, mut t: Id) -> Id {
        loop {
            let (f, args) = self.spine(t);
            t = match self.node(f) {
                Hole(h) => match self.values[h as usize] { Some(v) => self.apply(v, &args), None => return t },
                Lam(_, _) if !args.is_empty() => {
                    let (mut f, mut k) = (f, 0);
                    while let (Lam(_, b), true) = (self.node(f), k < args.len()) { f = self.put(b, args[k]); k += 1; }
                    self.apply(f, &args[k..])
                }
                Proj(c, i, a) => {
                    let Some(v) = self.field(c, i, a) else { return t };
                    self.apply(v, &args)
                }
                _ => return t,
            };
        }
    }

    /// Field `i` of `a` if `a` opens to the constructor of the structure `c`.
    fn field(&mut self, c: u32, i: u32, a: Id) -> Option<Id> {
        let ctor = *self.lib.ctors.get(&c)?.first()?;
        let params = self.arity(c);
        let mut a = self.head(a);
        for _ in 0..40 {
            let (f, args) = self.spine(a);
            if self.node(f) == Const(ctor) { return args.get(params + i as usize).copied(); }
            let o = self.open(a)?;
            a = self.head(o);
        }
        None
    }

    fn arity(&mut self, c: u32) -> usize {
        let (mut t, mut n) = (self.statement(c), 0);
        while let Pi(_, b) = self.node(t) { t = b; n += 1; }
        n
    }

    /// Opens the definition at the head.
    fn open(&mut self, t: Id) -> Option<Id> {
        self.fuel = self.fuel.checked_sub(20)?;
        let (f, args) = self.spine(t);
        let Const(c) = self.node(f) else { return None };
        if c == u32::MAX { return None; }
        let d = self.lib.pack.decl(c);
        if !matches!(d.kind, Kind::Def) { return None; }
        let v = self.read(*d.values.first()?);
        Some(self.apply(v, &args))
    }

    pub fn whnf(&mut self, t: Id) -> Id {
        let mut t = self.head(t);
        while let Some(o) = self.open(t) { t = self.head(o); }
        t
    }

    pub fn infer(&mut self, t: Id) -> Option<Id> {
        if !self.has_hole(t) && let Some(&r) = self.kinds.get(&t) { return r; }
        self.fuel = self.fuel.checked_sub(1)?;
        let r = match self.node(t) {
            Local(n) => Some(self.locals[n as usize]),
            Hole(n) => Some(self.types[n as usize]),
            Const(u32::MAX) | Var(_) => None,
            Const(c) => Some(self.statement(c)),
            Sort(_) => Some(self.mk(Sort(false))),
            Nat(_) | Str(_) => None,
            App(..) => {
                let (f, args) = self.spine(t);
                let mut ty = self.infer(f)?;
                for a in args {
                    if !matches!(self.node(ty), Pi(..)) { ty = self.whnf(ty); }
                    let Pi(_, b) = self.node(ty) else { return None };
                    ty = self.put(b, a);
                }
                Some(ty)
            }
            Lam(a, b) => {
                let x = self.local(a);
                let b = self.put(b, x);
                let ty = self.infer(b)?;
                let Local(n) = self.node(x) else { unreachable!() };
                let ty = self.bind(ty, &[n]);
                Some(self.mk(Pi(a, ty)))
            }
            Pi(a, b) => {
                let x = self.local(a);
                let b = self.put(b, x);
                let p = self.is_prop(b);
                Some(self.mk(Sort(p)))
            }
            Proj(c, i, a) => {
                let ty = self.infer(a)?;
                let ty = self.whnf(ty);
                let (_, params) = self.spine(ty);
                let ctor = *self.lib.ctors.get(&c)?.first()?;
                let mut ty = self.statement(ctor);
                for p in params { let Pi(_, b) = self.node(ty) else { return None }; ty = self.put(b, p); }
                for k in 0..i { let Pi(_, b) = self.node(ty) else { return None }; let v = self.mk(Proj(c, k, a)); ty = self.put(b, v); }
                let Pi(ty, _) = self.node(ty) else { return None };
                Some(ty)
            }
        };
        if !self.has_hole(t) && self.fuel > 0 { self.kinds.insert(t, r); }
        r
    }

    /// Is the type `t` a proposition?
    pub fn is_prop(&mut self, t: Id) -> bool {
        let Some(k) = self.infer(t) else { return false };
        let k = self.whnf(k);
        self.node(k) == Sort(true)
    }

    fn is_proof(&mut self, t: Id) -> bool { matches!(self.infer(t), Some(ty) if self.is_prop(ty)) }

    /// `fun` over the given locals, without the `fun`s: the locals become loose variables, the last one the innermost.
    fn bind(&mut self, t: Id, xs: &[u32]) -> Id {
        fn go(s: &mut Terms, t: Id, d: u32, xs: &[u32], memo: &mut HashMap<(Id, u32), Id>) -> Id {
            if let Some(&r) = memo.get(&(t, d)) { return r; }
            let n = match s.node(t) {
                App(a, b) => App(go(s, a, d, xs, memo), go(s, b, d, xs, memo)),
                Lam(a, b) => Lam(go(s, a, d, xs, memo), go(s, b, d + 1, xs, memo)),
                Pi(a, b) => Pi(go(s, a, d, xs, memo), go(s, b, d + 1, xs, memo)),
                Proj(c, i, a) => Proj(c, i, go(s, a, d, xs, memo)),
                Local(n) => match xs.iter().rposition(|&x| x == n) { Some(k) => Var(d + (xs.len() - 1 - k) as u32), None => Local(n) },
                Var(i) if i >= d => Var(i + xs.len() as u32),
                n => n,
            };
            let r = s.mk(n);
            memo.insert((t, d), r);
            r
        }
        go(self, t, 0, xs, &mut HashMap::new())
    }

    /// May `t` stand in hole `h`: no variable from under a binder, not the hole itself.
    fn fits(&self, t: Id, h: u32) -> bool {
        let (mut todo, mut seen) = (vec![t], HashSet::new());
        while let Some(t) = todo.pop() {
            if !seen.insert(t) { continue; }
            match self.node(t) {
                App(a, b) | Lam(a, b) | Pi(a, b) => todo.extend([a, b]),
                Proj(_, _, a) => todo.push(a),
                Local(n) if n >= self.outer => return false,
                Hole(k) if k == h => return false,
                _ => {}
            }
        }
        true
    }

    pub fn mark(&self) -> usize { self.trail.len() }

    pub fn undo(&mut self, mark: usize) { while self.trail.len() > mark { let h = self.trail.pop().unwrap(); self.values[h as usize] = None; } }

    pub fn fill(&mut self, h: u32, v: Id) { self.values[h as usize] = Some(v); self.trail.push(h); }

    fn assign(&mut self, h: u32, args: &[Id], v: Id) -> bool {
        let v = self.full(v);
        let mut xs = vec![];
        for &a in args {
            let a = self.head(a);
            match self.node(a) { Local(n) if n >= self.outer && !xs.contains(&n) => xs.push(n), _ => return false }
        }
        let mut b = self.bind(v, &xs);
        for (k, &x) in xs.iter().enumerate().rev() { let ty = self.locals[x as usize]; let ty = self.full(ty); let ty = self.bind(ty, &xs[..k]); b = self.mk(Lam(ty, b)); }
        if !self.fits(b, h) { return false; }
        self.fill(h, b);
        true
    }

    /// Makes `s` and `t` equal by filling holes; on `false` nothing is filled.
    pub fn unify(&mut self, s: Id, t: Id) -> bool {
        if s == t { return true; }
        let plain = !self.has_hole(s) && !self.has_hole(t);
        if plain && self.same.contains(&(s, t)) { return true; }
        if plain && self.other.contains(&(s, t)) { return false; }
        let mark = self.mark();
        let ok = self.compare(s, t);
        if !ok { self.undo(mark); }
        if plain && ok { self.same.insert((s, t)); }
        if plain && !ok && self.fuel > 0 { self.other.insert((s, t)); }
        ok
    }

    fn compare(&mut self, s: Id, t: Id) -> bool {
        let Some(f) = self.fuel.checked_sub(1) else { return false };
        self.fuel = f;
        let (s, t) = (self.head(s), self.head(t));
        if s == t { return true; }
        let ((f, xs), (g, ys)) = (self.spine(s), self.spine(t));
        let (nf, ng) = (self.node(f), self.node(g));
        match (nf, ng) {
            (Hole(h), Hole(k)) if h == k && xs.len() == ys.len() => return self.all(&xs, &ys),
            (Hole(h), _) => return self.assign(h, &xs, t) || self.rough(f, &xs, t),
            (_, Hole(k)) => return self.assign(k, &ys, s) || self.rough(g, &ys, s),
            (Lam(a, b), Lam(c, d)) | (Pi(a, b), Pi(c, d)) if matches!((nf, ng), (Lam(..), Lam(..)) | (Pi(..), Pi(..))) => {
                if !self.unify(a, c) { return false; }
                let x = self.local(c);
                let (b, d) = (self.put(b, x), self.put(d, x));
                return self.unify(b, d);
            }
            (Lam(a, b), _) | (_, Lam(a, b)) => {
                let o = if matches!(nf, Lam(..)) { t } else { s };
                let x = self.local(a);
                let (b, o) = (self.put(b, x), self.mk(App(o, x)));
                if self.unify(b, o) { return true; }
            }
            (Sort(a), Sort(b)) => return a == b,
            (Proj(c, i, a), Proj(d, j, b)) if c == d && i == j && xs.len() == ys.len() => {
                let mark = self.mark();
                if self.unify(a, b) && self.all(&xs, &ys) { return true; }
                self.undo(mark);
            }
            _ if f == g && xs.len() == ys.len() => {
                let mark = self.mark();
                if self.all(&xs, &ys) { return true; }
                self.undo(mark);
            }
            _ => {}
        }
        if self.is_proof(t) && self.is_proof(s) { return true; }
        // Open the later definition: it may be made of the earlier one.
        let rank = |n: Node| if let Const(c) = n { c } else { 0 };
        let (os, ot) = (self.open(s), self.open(t));
        let (s, t, c) = match (os, ot) {
            (Some(a), Some(b)) if rank(nf) == rank(ng) => (a, b, rank(nf)),
            (Some(a), Some(_)) if rank(nf) > rank(ng) => (a, t, rank(nf)),
            (_, Some(b)) => (s, b, rank(ng)),
            (Some(a), None) => (a, t, rank(nf)),
            (None, None) => { self.last = Some((s, t)); return false }
        };
        let ok = self.unify(s, t);
        if ok { self.opened.push(c); }
        ok
    }

    fn all(&mut self, xs: &[Id], ys: &[Id]) -> bool {
        xs.iter().zip(ys).all(|(&x, &y)| self.unify(x, y) || { let (x, y) = (self.full(x), self.full(y)); self.is_proof(y) && self.is_proof(x) })
    }

    /// `?h a b` against `f x a b`: the hole takes what stands in front.
    fn rough(&mut self, h: Id, xs: &[Id], t: Id) -> bool {
        let (g, ys) = self.spine(t);
        if xs.is_empty() || ys.len() < xs.len() { return false; }
        let k = ys.len() - xs.len();
        let g = self.apply(g, &ys[..k]);
        self.unify(h, g) && self.all(xs, &ys[k..])
    }

    /// The term in short, for people: last parts of names, no instances.
    pub fn show(&mut self, t: Id, depth: u32) -> String {
        let t = self.full(t);
        let (f, args) = self.spine(t);
        let head = match self.node(f) {
            Const(u32::MAX) => "?".into(),
            Const(c) => { let n = self.lib.pack.name(self.lib.pack.decl(c).name); n.rsplit('.').next().unwrap_or("").to_string() }
            Local(n) => format!("x{n}"),
            Hole(n) => format!("?{n}"),
            Var(i) => format!("#{i}"),
            Sort(p) => if p { "Prop".into() } else { "Type".into() },
            Nat(s) | Str(s) => String::from_utf8_lossy(self.lib.pack.string(s)).into_owned(),
            Lam(_, b) => format!("(fun {})", self.show(b, depth.saturating_sub(1))),
            Pi(a, b) => format!("({} → {})", self.show(a, depth.saturating_sub(1)), self.show(b, depth.saturating_sub(1))),
            Proj(_, i, a) => format!("{}.{i}", self.show(a, depth.saturating_sub(1))),
            App(..) => unreachable!(),
        };
        if depth == 0 { return if args.is_empty() { head } else { format!("{head} ..") }; }
        if head == "OfNat" { return head; }
        if head == "ofNat" && args.len() == 3 { return self.show(args[1], depth); }
        let mut out = head;
        for a in args {
            let s = self.show(a, depth - 1);
            if s.starts_with("(inst") || s.starts_with("inst") || s.starts_with("(to") { continue; }
            out += " ";
            out += &s;
        }
        if out.contains(' ') { format!("({out})") } else { out }
    }
}
