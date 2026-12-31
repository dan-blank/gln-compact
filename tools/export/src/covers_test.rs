//! Small made-up terms, from text to answer: `(all x T b)`, `(fun x T b)`, `(le a b)`, `(ne a b)`, numbers; everything else is applied as it stands.
use crate::line::{Decl, Expr, Kind, Level, Line, Part};
use crate::pack::{self, Pack, Packer, Term};
use std::collections::HashMap;
use std::path::PathBuf;

struct Made { p: Packer, dir: PathBuf, names: HashMap<String, u32>, terms: u32, rows: HashMap<String, u32>, decls: u32, cites: Vec<Vec<u32>>, here: Vec<u32> }

impl Made {
    fn new(test: &str) -> Made {
        let dir = std::env::temp_dir().join(format!("covers-{}-{test}", std::process::id()));
        std::fs::create_dir_all(dir.join("whole")).unwrap();
        let mut m = Made { p: Packer::new(&dir.join("whole")).unwrap(), dir, names: HashMap::new(), terms: 0, rows: HashMap::new(), decls: 0, cites: vec![], here: vec![] };
        m.p.add(Line::Level { id: 1, level: Level::Succ(0) }).unwrap();
        for (n, t) in [
            ("Nat", "Type"), ("LE", "(all a Type Type)"), ("instLE", "(LE Nat)"), ("LE.le", "(all a Type (all i (LE a) (all x a (all y a Prop))))"),
            ("Ne", "(all a Type (all x a (all y a Prop)))"), ("Eq", "(all a Type (all x a (all y a Prop)))"), ("OfNat", "(all a Type (all n Nat Type))"),
            ("OfNat.ofNat", "(all a Type (all n Nat (all i (OfNat a n) a)))"), ("instOf", "(all n Nat (OfNat Nat n))"), ("Nat.Prime", "(all p Nat Prop)"), ("Iff", "(all a Prop (all b Prop Prop))"),
            ("Finite", "(all x Nat Prop)"), ("Q", "(all p Nat Prop)"), ("P", "(all p Nat Prop)"), ("pow", "(all a Nat (all b Nat Nat))"), ("mul", "(all a Nat (all b Nat Nat))"), ("pred", "(all a Nat Nat)"),
        ] { m.add(Kind::Axiom, &[(n, t, "")]); }
        m
    }

    fn name(&mut self, n: &str) -> u32 {
        if let Some(&i) = self.names.get(n) { return i; }
        let id = self.names.len() as u32 + 1;
        self.p.add(Line::Name { id, prefix: 0, part: Part::Text(n.into()) }).unwrap();
        self.names.insert(n.into(), id);
        id
    }

    fn mk(&mut self, expr: Expr) -> u32 { self.p.add(Line::Expr { id: self.terms, expr }).unwrap(); self.terms += 1; self.terms - 1 }

    fn constant(&mut self, n: &str) -> u32 {
        if let Some(&r) = self.rows.get(n) { self.here.push(r); }
        let name = self.name(n);
        self.mk(Expr::Const { name, levels: vec![] })
    }

    fn apply(&mut self, fun: &str, args: &[u32]) -> u32 { let mut fun = self.constant(fun); for &arg in args { fun = self.mk(Expr::App { fun, arg }); } fun }

    fn term(&mut self, words: &mut std::vec::IntoIter<String>, bound: &mut Vec<String>) -> u32 {
        let w = words.next().unwrap();
        if w != "(" {
            if w == "Prop" { return self.mk(Expr::Sort(0)); }
            if w == "Type" { return self.mk(Expr::Sort(1)); }
            if let Some(k) = bound.iter().rev().position(|b| *b == w) { return self.mk(Expr::Var(k as u32)); }
            if w.parse::<u32>().is_ok() { let (t, n) = (self.constant("Nat"), self.mk(Expr::Nat(w.into()))); let i = self.apply("instOf", &[n]); return self.apply("OfNat.ofNat", &[t, n, i]); }
            return self.constant(&w);
        }
        let head = words.next().unwrap();
        if head == "all" || head == "fun" {
            let x = words.next().unwrap();
            let ty = self.term(words, bound);
            bound.push(x);
            let body = self.term(words, bound);
            bound.pop();
            assert_eq!(words.next().unwrap(), ")");
            return self.mk(if head == "all" { Expr::Pi { ty, body } } else { Expr::Lam { ty, body } });
        }
        let mut args = vec![];
        while words.as_slice()[0] != ")" { args.push(self.term(words, bound)); }
        words.next();
        match head.as_str() {
            "le" => { let (t, i) = (self.constant("Nat"), self.constant("instLE")); self.apply("LE.le", &[t, i, args[0], args[1]]) }
            "ne" => { let t = self.constant("Nat"); self.apply("Ne", &[t, args[0], args[1]]) }
            "eq" => { let t = self.constant("Nat"); self.apply("Eq", &[t, args[0], args[1]]) }
            h => self.apply(h, &args),
        }
    }

    fn read(&mut self, s: &str) -> u32 { self.term(&mut s.replace('(', " ( ").replace(')', " ) ").split_whitespace().map(String::from).collect::<Vec<_>>().into_iter(), &mut vec![]) }

    /// Name, type and, unless empty, value of what one line of the export brings.
    fn add(&mut self, kind: Kind, all: &[(&str, &str, &str)]) {
        let mut out = vec![];
        for (k, &(n, ty, value)) in all.iter().enumerate() {
            self.rows.insert(n.into(), self.decls + k as u32);
            let ty = self.read(ty);
            self.cites.push(std::mem::take(&mut self.here));
            let values = if value.is_empty() { vec![] } else { vec![self.read(value)] };
            self.cites.push(std::mem::take(&mut self.here));
            out.push(Decl { kind: if k == 0 { kind } else { Kind::Ctor }, name: self.name(n), levels: vec![], ty, values });
        }
        self.decls += all.len() as u32;
        self.p.add(Line::Decls(out)).unwrap();
    }

    fn theorems(&mut self, all: &[(&str, &str)]) { for (n, t) in all { self.add(Kind::Theorem, &[(n, t, "Nat")]); } }

    /// The answers for the pairs, from the tables without proofs: answer, reason and notes.
    fn ask(self, pairs: &[(&str, &str)]) -> Vec<(String, String)> {
        let t = self.write(pairs, &[]).0;
        t.lines().skip(1).map(|l| { let f: Vec<&str> = l.split('\t').collect(); (f[0].into(), format!("{} {}", f[3], f[4])) }).collect()
    }

    /// The whole answer and the places. `text`: the declarations that stand in the text.
    fn write(self, pairs: &[(&str, &str)], text: &[&str]) -> (String, String) {
        let d = &self.dir;
        self.p.finish().unwrap();
        let (mut flat, mut ends) = (vec![], vec![]);
        for c in &self.cites { flat.extend_from_slice(c); ends.push(flat.len() as u64); }
        std::fs::write(d.join("cited"), bytemuck::cast_slice(&flat)).unwrap();
        std::fs::write(d.join("cited.ends"), bytemuck::cast_slice(&ends)).unwrap();
        std::fs::write(d.join("files"), text.iter().map(|n| format!("B\tF.lean\t1\t1\ttheorem\t{n}\n")).collect::<String>()).unwrap();
        std::fs::write(d.join("pairs"), pairs.iter().map(|(a, b)| format!("{a}\t{b}\n")).collect::<String>()).unwrap();
        pack::cut(&d.join("whole"), &d.join("pack")).unwrap();
        same_claims(&Pack::open(&d.join("whole")).unwrap(), &Pack::open(&d.join("pack")).unwrap());
        crate::pairs::pairs(&d.join("pack"), d, &d.join("files"), &d.join("pairs"), &d.join("out")).unwrap();
        let read = |n: &str| std::fs::read_to_string(d.join(n)).unwrap();
        let t = (read("out"), read("out.positions"));
        std::fs::remove_dir_all(d).unwrap();
        t
    }
}

/// `cut` keeps every constant with its statement and the values of definitions, and no proof.
fn same_claims(whole: &Pack, cut: &Pack) {
    fn same(a: &Pack, b: &Pack, x: u32, y: u32) -> bool {
        match (a.term(x), b.term(y)) {
            (Term::App(p, q), Term::App(r, s)) | (Term::Lam(p, q), Term::Lam(r, s)) | (Term::Pi(p, q), Term::Pi(r, s)) => same(a, b, p, r) && same(a, b, q, s),
            (Term::Var(p), Term::Var(q)) | (Term::Sort(p), Term::Sort(q)) | (Term::Nat(p), Term::Nat(q)) => p == q,
            (Term::Const(n, ..), Term::Const(m, ..)) => a.name(n) == b.name(m),
            _ => false,
        }
    }
    assert_eq!(whole.decls(), cut.decls());
    for i in 0..whole.decls() {
        let (a, b) = (whole.decl(i), cut.decl(i));
        assert!(a.name == b.name && same(whole, cut, a.ty, b.ty), "statement of constant {i}");
        let kept = if a.kind == Kind::Def { a.values } else { &[] };
        assert!(kept.len() == b.values.len() && kept.iter().zip(b.values).all(|(x, y)| same(whole, cut, *x, *y)), "value of constant {i}");
    }
}

fn check(got: Vec<(String, String)>, want: &[(&str, &str)]) {
    for (k, (g, w)) in got.iter().zip(want).enumerate() { assert!(g.0 == w.0 && g.1.contains(w.1), "pair {k}: got {g:?}, wanted {w:?}"); }
    assert_eq!(got.len(), want.len());
}

#[test]
fn conclusion_and_assumptions() {
    let mut m = Made::new("plain");
    m.theorems(&[
        ("b", "(all p Nat (all h (P p) (Q p)))"), ("same", "(all q Nat (all k (P q) (Q q)))"), ("less", "(all p Nat (Q p))"), ("more", "(all p Nat (all h (P p) (all k (Finite p) (Q p))))"),
        ("other", "(all p Nat (all h (P p) (P p)))"),
    ]);
    check(m.ask(&[("same", "b"), ("less", "b"), ("more", "b"), ("other", "b"), ("b", "less")]), &[("yes", ""), ("yes", "1 inputs"), ("no", "asks for more: (Finite"), ("no", "concludes something else"), ("no", "asks for more: (P")]);
}

#[test]
fn odd_prime_gives_two_le() {
    let mut m = Made::new("odd");
    m.theorems(&[
        ("odd", "(all p Nat (all h (Nat.Prime p) (all k (ne p 2) (Q p))))"), ("two", "(all p Nat (all h (Nat.Prime p) (all k (le 2 p) (Q p))))"), ("three", "(all p Nat (all k (le 3 p) (Q p)))"),
        ("four", "(all p Nat (all k (le 4 p) (Q p)))"), ("bare", "(all p Nat (all k (ne p 2) (Q p)))"),
    ]);
    check(m.ask(&[("two", "odd"), ("three", "odd"), ("four", "odd"), ("odd", "two"), ("two", "bare")]), &[("yes", ""), ("yes", ""), ("no", "asks for more"), ("no", "asks for more"), ("no", "asks for more")]);
}

/// The find of 30 Dec 2026: x ^ (p - 1) = 1 for odd p, x ^ (p * (p - 1)) = 1 for every p.
#[test]
fn changed_constant() {
    let mut m = Made::new("constant");
    m.theorems(&[
        ("all", "(all p Nat (all x Nat (Iff (Finite x) (eq (pow x (mul p (pred p))) 1))))"), ("odd", "(all p Nat (all h (ne p 2) (all x Nat (Iff (Finite x) (eq (pow x (pred p)) 1)))))"),
        ("again", "(all p Nat (all x Nat (Iff (Finite x) (eq (pow x (pred p)) 1))))"),
    ]);
    check(m.ask(&[("all", "odd"), ("again", "odd")]), &[("no", "concludes something else"), ("yes", "")]);
}

#[test]
fn structure_that_extends_another() {
    let mut m = Made::new("structure");
    m.add(Kind::Inductive, &[("Weak", "(all p Nat Prop)", ""), ("Weak.mk", "(all p Nat (all h (le 2 p) (Weak p)))", "")]);
    m.add(Kind::Inductive, &[("Strong", "(all p Nat Prop)", ""), ("Strong.mk", "(all p Nat (all w (Weak p) (all h (ne p 2) (Strong p))))", "")]);
    m.theorems(&[("strong", "(all p Nat (all s (Strong p) (Q p)))"), ("weak", "(all p Nat (all s (Weak p) (Q p)))"), ("two", "(all p Nat (all s (le 2 p) (Q p)))")]);
    check(m.ask(&[("weak", "strong"), ("two", "strong"), ("strong", "weak")]), &[("yes", ""), ("yes", ""), ("no", "asks for more: (Strong")]);
}

#[test]
fn order_of_inputs() {
    let mut m = Made::new("order");
    m.theorems(&[("ab", "(all p Nat (all h (P p) (all k (Finite p) (Q p))))"), ("ba", "(all p Nat (all k (Finite p) (all h (P p) (Q p))))")]);
    check(m.ask(&[("ba", "ab")]), &[("yes", "other order")]);
}

/// A definition that is replaced everywhere, and whose version for all primes claims less.
#[test]
fn changed_definition() {
    let mut m = Made::new("definition");
    m.add(Kind::Def, &[("Good", "(all p Nat Prop)", "(fun p Nat (le 3 p))")]);
    m.add(Kind::Def, &[("Good'", "(all p Nat Prop)", "(fun p Nat (le 2 p))")]);
    m.theorems(&[("b", "(all p Nat (all h (Good p) (Q p)))"), ("a", "(all p Nat (all h (Good' p) (Q p)))"), ("three", "(all p Nat (all h (le 3 p) (Q p)))"), ("b3", "(all p Nat (all h (Good p) (Q p)))")]);
    check(m.ask(&[("Good'", "Good"), ("a", "b"), ("three", "b3")]), &[("no", "says less"), ("yes", ""), ("no", "asks for more")]);
}

/// Where a statement names a definition that changes: `+` it is claimed, `-` it is asked for. And what a proof applies that asks for an odd prime.
#[test]
fn places_in_a_statement() {
    let mut m = Made::new("places");
    m.add(Kind::Def, &[("Good", "(all p Nat Prop)", "(fun p Nat (le 3 p))")]);
    m.add(Kind::Def, &[("Good'", "(all p Nat Prop)", "(fun p Nat (le 2 p))")]);
    m.add(Kind::Def, &[("Denies", "(all a Prop Prop)", "(fun a Prop (all h a (Q 1)))")]);
    m.add(Kind::Inductive, &[("Holds", "(all p Nat Prop)", ""), ("Holds.mk", "(all p Nat (all h (Good p) (Holds p)))", "")]);
    m.theorems(&[
        ("asks", "(all p Nat (all h (Good p) (Q p)))"), ("claims", "(all p Nat (Good p))"), ("twice", "(all p Nat (all h (all g (Good p) (Q p)) (P p)))"), ("argument", "(Denies (Good 1))"),
        ("odd", "(all p Nat (all h (Nat.Prime p) (all k (ne p 2) (Good p))))"), ("field", "(all p Nat (all h (Holds p) (Q p)))"), ("neither", "(all p Nat (all h (P p) (Q p)))"), ("not_two", "(all p Nat (all k (ne p 2) (Good p)))"),
    ]);
    m.add(Kind::Theorem, &[("user", "(Good 1)", "odd")]);
    let text = ["Good", "Good'", "Denies", "Holds", "asks", "claims", "twice", "argument", "odd", "field", "neither", "not_two", "user"];
    let t = m.write(&[("Good'", "Good")], &text).1;
    let of: HashMap<&str, (Vec<&str>, &str)> = t.lines().map(|l| { let f: Vec<&str> = l.split('\t').collect(); (f[0], (f[1].split(' ').collect(), f[2])) }).collect();
    let want: [(&str, &[&str], &str); 8] = [
        ("asks", &["-Good"], ""), ("claims", &["+Good"], ""), ("twice", &["+Good"], ""), ("argument", &["-Good"], ""), ("odd", &["-≠2", "+Good"], ""), ("field", &["-Holds"], ""), ("user", &["+Good"], "odd"),
        ("not_two", &["+Good"], ""), // 2 and p, but nothing says that p is a prime
    ];
    for (n, places, proof) in want { assert_eq!(of.get(n), Some(&(places.to_vec(), proof)), "{n}, all: {t}"); }
    assert_eq!(of["Holds"].0, ["+Good"]);
    assert!(!of.contains_key("neither"));
}

/// Who uses B: a helper that Lean made counts as its parent; `stay` counts only those that no pair names.
#[test]
fn callers_that_stay() {
    let mut m = Made::new("callers");
    m.theorems(&[("b", "(all p Nat (Q p))"), ("a", "(all p Nat (Q p))")]);
    for n in ["u", "u.helper", "v", "w"] { m.add(Kind::Theorem, &[(n, "(P 1)", "b")]); }
    m.theorems(&[("w'", "(P 1)")]);
    let t = m.write(&[("a", "b"), ("w'", "w")], &["a", "b", "u", "v", "w", "w'"]).0;
    let f: Vec<&str> = t.lines().nth(1).unwrap().split('\t').collect();
    assert_eq!(f[5..], ["3", "2", "u v", "F.lean"]);
}
