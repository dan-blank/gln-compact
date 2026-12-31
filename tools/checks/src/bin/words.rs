#![allow(dead_code)]
// words TREE BEFORE GONE TABLE LIBRARY OUT: the independent look at the text that will be compiled, after the deletions are written.
// For every word outside comments and strings whose last part is the last name of a declaration that went (GONE: file<tab>names): what can it mean now?
// It shares no rule with `export` or `auto`: reader and namespaces are those of opens.rs, the binders are read here from plain patterns.
//   TREE    the final text      BEFORE  the text before the deletions (only its imports are read)
//   TABLE   declarations.tsv of BEFORE, for generated names of what stays      LIBRARY  the names of core and Mathlib
// Told (exit 1), one row each in OUT/words.tsv:
//   path    not bound here, and as written (namespaces, `open`) it meant one that went and can mean nothing that is left
//   field   `x.foo`, and nothing with this last name is left
//   loud    bound here by a plain pattern, but the name looks like a theorem's (two `_`, or a capital inside) and one that went could be meant
// In OUT/none.tsv, exit 0: not bound here by a pattern that this program knows, nothing with this last name is left, but none that went could be meant as written.
// Counted only: local (bound), stays, other (one with this last name is left), space (part of a namespace), syntax (a word of a notation), apart (the file never saw the one that went), named (`foo := ` as argument).
include!("../names.rs");
use std::collections::BTreeMap;

fn id_rest(c: char) -> bool { let u = c as u32; c.is_ascii_alphanumeric() || "_'!?«»".contains(c) || letter(u) || (0x2080..=0x2089).contains(&u) || (0x2090..=0x209c).contains(&u) || (0x1d62..=0x1d6a).contains(&u) || u == 0x2c7c }
fn letter(u: u32) -> bool {
    (0x3b1..=0x3c9).contains(&u) && u != 0x3bb || (0x391..=0x3a9).contains(&u) && u != 0x3a0 && u != 0x3a3 || (0x3ca..=0x3fb).contains(&u) || (0x1f00..=0x1ffe).contains(&u)
    || (0x2100..=0x214f).contains(&u) || (0x1d49c..=0x1d59f).contains(&u) || (0xc0..=0x17f).contains(&u) && u != 0xd7 && u != 0xf7
}
/// The tokens of opens.rs, with identifiers cut as Lean cuts them (`x²`, `Aᵀ`, `λx`).
fn tokens(t: &str) -> Vec<Tok<'_>> {
    let mut o = vec![];
    for k in lex(t) {
        if k.k != K::Id || k.s.chars().all(|c| c == '.' || id_rest(c)) { o.push(k); continue }
        let (mut i, mut first) = (0, k.first);
        while i < k.s.len() {
            let r = &k.s[i..]; let c = r.chars().next().unwrap();
            let (kind, n) = if c != '.' && id_rest(c) && !c.is_ascii_digit() { (K::Id, r.find(|c| c != '.' && !id_rest(c)).unwrap_or(r.len())) } else { (K::Sym, c.len_utf8()) };
            let s = if kind == K::Id { r[..n].trim_end_matches('.') } else { &r[..n] };
            o.push(Tok { k: kind, s, line: k.line, col: k.col + i as u32, first }); first = false; i += s.len().max(1);
        }
    }
    o
}
fn last(n: &str) -> &str { n.rsplit('.').next().unwrap() }
fn loud(w: &str) -> bool { w.matches('_').count() >= 2 || w.chars().skip(1).any(|c| c.is_uppercase()) }
fn open(s: &str) -> bool { matches!(s, "(" | "{" | "[" | "⟨" | "⦃" | "⟦") }
fn shut(s: &str) -> bool { matches!(s, ")" | "}" | "]" | "⟩" | "⦄" | "⟧") }

/// Where a span binds names: name -> index of the first token that binds it.
struct Binds<'a, 'b> { k: &'b [Tok<'a>], end: usize, at: HashMap<&'a str, usize>, fields: HashSet<&'a str>, head: bool }
impl<'a> Binds<'a, '_> {
    fn s(&self, i: usize) -> &'a str { if i < self.end { self.k[i].s } else { "" } }
    fn two(&self, i: usize, s: &str) -> bool { s.chars().enumerate().all(|(n, c)| self.s(i + n).chars().eq([c])) }
    fn id(&self, i: usize) -> bool { i < self.end && self.k[i].k == K::Id && !self.s(i).contains('.') }
    fn add(&mut self, i: usize) { let n = self.k[i].s; let e = self.at.entry(n).or_insert(i); *e = (*e).min(i) }
    /// Binders from `i` until `stop` says so outside brackets. `all`: a row of names binds all of them (`fun x y`), else only what follows the first (`| succ n`).
    /// In round brackets a row of names binds only before a colon: `(x y : T)`, not `(foo x)`.
    fn take(&mut self, mut i: usize, all: bool, stop: impl Fn(&Self, usize) -> bool) -> usize {
        let (mut stack, mut row, mut ty): (Vec<&str>, Vec<usize>, bool) = (vec![], vec![], false); // ty: behind a colon
        loop {
            let done = i >= self.end || stack.is_empty() && stop(self, i);
            let s = if done { "" } else { self.s(i) };
            if !done && self.k[i].k == K::Id { if !ty { row.push(i) } i += 1; continue }
            if !row.is_empty() {
                let top = stack.last().copied().unwrap_or("");
                let r = std::mem::take(&mut row);
                let from = if s == ":" && !self.two(i, "::") || s == "@" || self.head && (top == "{" && s == "}" || top == "(" && s == ")" || top == "⦃" && s == "⦄") { 0 } else if top.is_empty() { if all || r.len() == 1 && !open(s) { 0 } else { 1 } } else if r.len() == 1 && !(open(s) && s != "⟨") { 0 } else { r.len() };
                for &j in &r[from.min(r.len())..] { if self.id(j) { self.add(j) } }
            }
            if done { return i }
            if self.two(i, "::") { i += 2; continue }
            if s == ":" { ty = true }
            if ty && (open(s)) { let mut d = 0; while i < self.end { if open(self.s(i)) { d += 1 } else if shut(self.s(i)) { d -= 1 } i += 1; if d == 0 { break } } continue }
            if open(s) { stack.push(s) } else if shut(s) { if stack.pop().is_none() { return i } ty = false } else if s == "," || s == "|" { if !stack.is_empty() { ty = false } }
            i += 1;
        }
    }
    /// `(x : T) {y : U} [i : V]` from i until `:`, `:=`, `|` or `where`
    fn header(&mut self, i: usize) { self.head = true; self.take(i, false, |b, i| matches!(b.s(i), ":" | "|" | "where" | "by" | "from" | "extends")); self.head = false }
    fn walk(&mut self, from: usize) {
        let mut i = from;
        while i < self.end {
            let (s, x) = (self.s(i), &self.k[i]);
            let line = x.line; let left = { let mut j = i; while j > 0 && !self.k[j].first { j -= 1 } self.k[j].col }; let col = x.col;
            let before = if i > from { self.s(i - 1) } else { "" };
            let tac = x.first || matches!(before, "by" | "·" | ";" | ">" | "|" | "⟨") || before == "(" && !matches!(s, "funext" | "ext" | "next");
            let here = move |b: &Self, i: usize| b.k[i].line != line && b.k[i].col <= col || matches!(b.s(i), ";" | "<" | "at" | "using" | ")" | "in" | "with") || b.two(i, "=>") || b.two(i, ":=");
            match s {
                "fun" | "λ" => { self.take(i + 1, true, |b, i| b.s(i) == "↦" || b.two(i, "=>")); }
                "∀" | "∃" | "∑" | "∏" | "∫" | "⋃" | "⋂" | "⨆" | "⨅" | "Σ" | "Π" | "∐" | "⨁" | "⨂" | "⨍" | "∮" | "⨿" => {
                    let mut j = i + 1;
                    while j < self.end && self.k[j].k == K::Sym && !open(self.s(j)) { j += 1 }
                    self.take(j, true, |b, i| matches!(b.s(i), "," | "∈" | "<" | ">" | "≤" | "≥" | "≠" | "⊆" | "∉" | "⊂" | "in" | "with" | "∣" | "="));
                }
                "have" | "haveI" | "let" | "letI" | "set" | "replace" | "let_fun" | "tfae_have" | "irreducible_def" => {
                    let mut j = i + 1;
                    while matches!(self.s(j), "mut" | "rec" | "+" | "-") { j += 1 }
                    if self.id(j) { self.add(j); self.header(j + 1) } else { self.take(j, false, |b, i| matches!(b.s(i), ":" | "←")); }
                }
                "suffices" | "by_cases" | "wlog" | "if" | "generalize" | "else" => { let j = i + 1 + matches!(self.s(i + 1), "if" | "!") as usize; if self.id(j) && self.s(j + 1) == ":" { self.add(j) }
                    if s == "generalize" { let mut j = i; while j < self.end && self.k[j].line == line { if (self.s(j) == "=" || self.s(j + 1 + 0) != "" && self.s(j) == ",") && self.id(j + 1) { self.add(j + 1) } j += 1 } } }
                "obtain" => { self.take(i + 1, true, |b, i| b.two(i, ":=")); }
                "with" => { let mut j = i + 1; if matches!(self.s(j), "←") { j += 1 }
                                        // `{ s with foo := ..}` binds nothing
                    if !(self.k.get(j + 1).is_some_and(|_| self.id(j)) && self.two(j + 1, ":=")) { self.take(j, true, |b, i| b.k[i].line != line && (b.k[i].col <= left || b.k[i].first && b.s(i) == "|") || matches!(b.s(i), ";" | "<" | ")" | "using" | "at") || b.two(i, "=>")); } }
                "intro" | "intros" | "rintro" | "ext" | "ext1" | "funext" | "next" | "case" | "case'" | "rename_i" | "choose" | "choose!" | "by_contra" | "by_contra!" | "enter" if tac => { let j = i + 1 + (self.s(i + 1) == "!") as usize; self.take(j, true, here); }
                "for" => { self.take(i + 1, true, |b, i| b.s(i) == "in"); }
                "universe" | "universes" => { self.take(i + 1, true, here); }
                "|" => { // an alternative, if `=>` comes before anything that a pattern cannot have
                    let (mut j, mut d) = (i + 1, 0i32);
                    let yes = loop { let s = self.s(j); if s.is_empty() || j > i + 120 || matches!(s, "fun" | "by" | "have" | "let" | "∀" | "∃" | "then" | "↦") { break false }
                        if d == 0 && self.two(j, "=>") { break true } if self.two(j, ":=") { break false }
                        if open(s) { d += 1 } else if shut(s) { d -= 1; if d < 0 { break false } } j += 1 };
                    if yes { self.take(i + 1, false, |b, i| b.two(i, "=>")); }
                }
                "{" if before == "." => { self.take(i + 1, true, |b, i| b.s(i) == "}"); }
                "{" if self.id(i + 1) && (matches!(self.s(i + 2), ":" | "|" | "∈" | "/" | "<" | "≤" | "≠" | "⊆" | "∣") && !self.two(i + 2, ":=")) => self.add(i + 1),
                // `(x y : T) →` and `(x : T) ×`
                "(" | "{" | "⦃" | "[" if self.id(i + 1) => {
                    let mut j = i + 1; while self.id(j) { j += 1 }
                    if self.s(j) == ":" && self.s(j + 1) != "=" { let e = j; let mut d = 1; while j < self.end && d > 0 { if open(self.s(j)) { d += 1 } else if shut(self.s(j)) { d -= 1 } j += 1 }
                        while matches!(self.s(j), "(" | "{" | "⦃" | "[") { let mut d = 0; while j < self.end { if open(self.s(j)) { d += 1 } else if shut(self.s(j)) { d -= 1 } j += 1; if d == 0 { break } } }
                        if matches!(self.s(j), "→" | "×" | "↦") { for q in i + 1..e { self.add(q) } } }
                }
                w if DECL.contains(&w) || w == "variable" || w == "example" => {
                    let mut j = i + 1; if j < self.end && self.k[j].k == K::Id && w != "variable" && w != "example" { j += 1 }
                    if self.s(j) == "." && self.s(j + 1) == "{" { self.take(j + 2, true, |b, i| b.s(i) == "}"); while j < self.end && self.s(j) != "}" { j += 1 } j += 1 }
                    if w == "variable" { self.take(j, true, |_, _| false); } else { self.header(j) }
                    if matches!(w, "structure" | "class" | "inductive" | "coinductive") { // names of fields; binders of fields
                        for q in j..self.end { if self.id(q) && (self.k[q].first || matches!(self.s(q - 1), "(" | "{" | "⦃" | "[")) { let mut e = q; while self.id(e) { e += 1 } if self.s(e) == ":" || self.k[q].first { for r in q..e.max(q + 1) { self.add(r); self.fields.insert(self.k[r].s); } } } }
                    }
                }
                _ => {}
            }
            // `foo x y := ..` as a field with arguments; `go (x : T) : ..` behind `where`
            if x.k == K::Id && (x.first || matches!(before, "{" | ",")) && !DECL.contains(&s) {
                let mut j = i + 1; while self.id(j) { j += 1 }
                if self.two(j, ":=") { for q in i + 1..j { self.add(q) } }
                else if x.first && matches!(self.s(j), "(" | "{" | "[" | "⟨") && self.id(i) { let mut q = j; let mut d = 0; while q < self.end && q < i + 400 { let s = self.s(q); if open(s) { d += 1 } else if shut(s) { d -= 1 } else if d == 0 && self.k[q].k != K::Id { break } q += 1 }
                    if self.two(q, ":=") || self.s(q) == ":" || self.two(q, "=>") { for q in i + 1..j { self.add(q) } let e = q; self.head = true; self.take(j, true, move |_, i| i >= e); self.head = false } }
            }
            i += 1;
        }
    }
}

struct Use { lines: Vec<u32>, path: String, comp: String, kind: char, // l: bound, n: `foo :=`, f: behind a dot or a later part, p: plain
    more: Option<String>, open: std::sync::Arc<Vec<String>> }
struct Seen { atoms: Vec<String>, imports: Vec<String>, gives: Vec<String>, uses: Vec<Use>, local: usize }

fn see(t: &str, gone: &HashMap<String, Vec<(String, usize)>>) -> Seen {
    let n_tactic = &mut 0usize;
    let f = read(t); let (mut w, mut g) = (Walk::default(), HashSet::<String>::new());
    let k = tokens(t);
    if !k.iter().any(|x| x.k == K::Id && x.s.split('.').any(|p| gone.contains_key(p))) {
        return Seen { atoms: atoms(&k), imports: f.imports, gives: vec![], uses: vec![], local: 0 }
    }
    let own = |n: &str, _: char, g: &mut HashSet<String>| { if gone.contains_key(last(n)) { g.insert(n.to_string()); } };
    let (mut uses, mut local) = (Vec::<Use>::new(), 0); let mut index = HashMap::<(String, char, Option<String>, usize), usize>::new(); let mut sets = HashMap::<Vec<String>, std::sync::Arc<Vec<String>>>::new();
    let begin: Vec<usize> = std::iter::once(0).chain(t.bytes().enumerate().filter(|x| x.1 == b'\n').map(|x| x.0 + 1)).collect();
    let mut vars: HashSet<&str> = HashSet::new();
    let starts: Vec<usize> = (0..k.len()).filter(|&i| i == 0 || k[i].first && k[i].col == 0 && (k[i].k == K::Id || k[i].s == "@") && !(k[i - 1].s == "]" && k[i-1].line + 1 >= k[i].line && attr(&k, i - 1))).chain([k.len()]).collect();
    for p in starts.windows(2) {
        let (a, b) = (p[0], p[1]);
        // namespaces: the commands of this span, read by opens.rs
        let lo = begin[k[a].line as usize - 1]; let hi = if b < k.len() { begin[k[b].line as usize - 1] } else { t.len() };
        for e in &read(&format!("prelude\n{}", &t[lo..hi])).evs {
            let keep = (matches!(e, Ev::Fresh) && a > 0 && k[a - 1].s == "in").then(|| w.temp.clone()); // `open X in` holds for the command below it
            w.step(e, &mut |n, c| if c != 'n' { own(n, c, &mut g) });
            if let Some(t) = keep { w.temp = t }
            if let Ev::Open { names, within, .. } | Ev::Quoted { names, within } = e { if *within { w.temp.extend(names.iter().cloned()) } else { w.opens.extend(names.iter().cloned()) } }
        }
        let head = k[a].s;
        let mut x = Binds { k: &k, end: b, at: HashMap::new(), fields: HashSet::new(), head: false };
        x.walk(a);
        if (a..b).any(|i| matches!(k[i].s, "variable" | "universe")) { for (n, _) in &x.at { vars.insert(n); } }
        // fields and constructors
        if let Some(d) = (a..b).find(|&i| k[i].k == K::Id && DECL.contains(&k[i].s)) { if matches!(k[d].s, "structure" | "class" | "inductive" | "coinductive") {
            let n = k.get(d + 1).map_or("", |n| if n.s == "inductive" { k.get(d + 2).map_or("", |n| n.s) } else { n.s }); let n = w.full(&clean(n));
            if let Some(e) = (d + 2..b).find(|&i| k[i].s == "extends") { for q in e + 1..b { if k[q].k == K::Id { let l = clean(last(k[q].s)); let mut c = l.chars(); if let Some(h) = c.next() { own(&format!("{n}.to{}{}", h.to_uppercase(), c.as_str()), '=', &mut g) } } if k[q].s == "where" { break } } }
            for (q, _) in (d + 2..b).map(|q| (q, 0)) { if k[q].k == K::Id && (k[q].first || matches!(k[q - 1].s, "|" | "(" | "{" | "[" | "⦃" | "private" | "protected") || k[q-1].k == K::Id) { own(&format!("{n}.{}", clean(k[q].s)), '=', &mut g) } }
        } }
        if matches!(head, "namespace" | "end" | "section" | "import" | "public" | "module" | "set_option") && !(a..b).any(|i| k[i].k == K::Id && DECL.contains(&k[i].s)) && !(a..b).any(|i| k[i].s == "variable") { continue }
        let mut spaces: Option<std::sync::Arc<Vec<String>>> = None;
        let mut skip = a; let mut within = None::<String>;
        for i in a..b {
            if matches!(k[i].s, "open" | "export") && k[i].k == K::Id && i + 1 < b && k[i + 1].k == K::Id { // the namespaces: opens.sh; the names in brackets: here
                let mut j = i + 1; while j < b && k[j].k == K::Id && (k[j].line == k[i].line || k[j].col > k[i].col) && !matches!(k[j].s, "in" | "hiding" | "renaming") { j += 1 }
                skip = j; if j < b && k[j].s == "(" { within = Some(clean(k[j - 1].s.trim_start_matches("_root_."))) } else if matches!(k.get(j).map_or("", |x| x.s), "hiding" | "renaming") { while skip < b && (k[skip].k == K::Id || matches!(k[skip].s, "→" | ",")) && k[skip].s != "in" { skip += 1 } } }
            if k[i].s == ")" { within = None }
            if k[i].k != K::Id || i < skip || i > a && k[i - 1].s == "?" || i > a && k[i - 1].s == "-" && k[i].s == "ac" { continue }
            let long; let s = if let Some(w) = &within { long = format!("{w}.{}", k[i].s); &long[..] } else { k[i].s.trim_start_matches("_root_.") };
            if i > a && matches!(k[i - 1].s, "namespace" | "end" | "section" | "set_option" | "open") || i > a && k[i-1].k == K::Id && DECL.contains(&k[i-1].s) { continue }
            let dotted = i > a && k[i - 1].s == "." && k[i - 1].line == k[i].line && k[i - 1].col + 1 == k[i].col;
            let n = s.split('.').count(); let mut at = 0;
            for (c, p) in s.split('.').enumerate() {
                at += p.len() + (c > 0) as usize;
                let p = p.trim_matches(|c| c == '«' || c == '»');
                if !gone.contains_key(p) || within.is_some() && at < s.len() { continue }
                if n == 1 && !dotted && matches!(p, "first" | "repeat" | "clear" | "ext" | "left" | "right" | "exact" | "change" | "use" | "split" | "ring" | "group" | "omega" | "simp" | "rename" | "set" | "show" | "norm_num" | "decide" | "infer_instance" | "all" | "using" | "at" | "only" | "with")
                    && (k[i].first || i > a && matches!(k[i - 1].s, "by" | "·" | ";" | ">" | "(" | "|" | ",") || k.get(i + 1).is_some_and(|x| x.s == "|") || matches!(k[i.max(1) - 1].s, "all_goals" | "any_goals" | "try") || i > a && k[i-1].s == "[" && k[i-2].s == "@") { *n_tactic += 1; continue }
                let bound = |q: &str| x.at.get(q).is_some_and(|&j| j <= i) || vars.contains(q);
                let one = s.split('.').next().unwrap(); let next = s[at..].strip_prefix('.').and_then(|r| r.split('.').next()).map(|q| format!("{p}.{q}"));
                let field = c == 0 && n == 1 && (k[i].first || i > a && matches!(k[i - 1].s, "{" | ",")) && { let (mut q, mut d) = (i + 1, 0); while q < b && q < i + 200 { let s = k[q].s; if open(s) { d += 1 } else if shut(s) { d -= 1; if d < 0 { break } } else if d == 0 && k[q].k != K::Id { break } q += 1 } x.two(q, ":=") };
                let alt = n == 1 && i > a && k[i - 1].s == "|" && k[i - 1].first || i > a + 1 && k[i - 1].s == "@" && k[i - 2].s == "|" && k[i - 2].first;
                let kind = if dotted { 'f' } else if within.is_some() { 'p' } else if field && !bound(p) { 'g' } else if alt { 'n' } else if c == 0 { if bound(p) { 'l' } else if n == 1 && x.two(i + 1, ":=") && i > a && k[i - 1].s == "(" { 'n' } else { 'p' } } else if bound(one) { 'f' } else { 'p' };
                if kind == 'l' && (!loud(p) || p.chars().count() <= 4 || x.fields.contains(p)) { local += 1; continue }
                let sp = spaces.get_or_insert_with(|| { let mut v = vec![format!("!{}", w.cur())]; v.extend(w.opens.iter().chain(&w.temp).cloned()); sets.entry(v).or_insert_with_key(|v| std::sync::Arc::new(v.clone())).clone() }).clone();
                let path = clean(&s[..at]);
                match index.entry((path.clone(), kind, next.clone(), std::sync::Arc::as_ptr(&sp) as usize)) {
                    std::collections::hash_map::Entry::Occupied(e) => uses[*e.get()].lines.push(k[i].line),
                    std::collections::hash_map::Entry::Vacant(e) => { e.insert(uses.len()); uses.push(Use { lines: vec![k[i].line], path, comp: p.into(), kind, more: next.clone(), open: sp }) }
                }
            }
        }
    }
    Seen { atoms: atoms(&k), imports: f.imports, gives: g.into_iter().collect(), uses, local: local + *n_tactic }
}
/// The words in quotes of `notation "Cv(" x ")"`, `syntax "descend"`, `macro`, ...: with them a word is no name.
fn atoms(k: &[Tok]) -> Vec<String> {
    let mut o = vec![];
    for (i, x) in k.iter().enumerate() { if x.k == K::Id && matches!(x.s, "notation" | "notation3" | "syntax" | "macro" | "elab" | "infix" | "infixl" | "infixr" | "prefix" | "postfix") {
        for y in &k[i + 1..k.len().min(i + 60)] { if y.first && y.col == 0 || y.s == ">" { break } if y.k == K::Str { for w in y.s.split(|c: char| !id_rest(c)).filter(|w| !w.is_empty()) { o.push(w.to_string()) } } } } }
    o
}
/// Is the `]` at i the end of `@[..]` ?
fn attr(k: &[Tok], i: usize) -> bool { let (mut d, mut j) = (0, i); loop { if k[j].s == "]" { d += 1 } else if k[j].s == "[" { d -= 1; if d == 0 { return j > 0 && k[j - 1].s == "@" } } if j == 0 { return false } j -= 1 } }
/// Can `path`, written where these namespaces are around and open, be the declaration `full`? Generous: an opened name may be relative to anything.
fn fits(full: &str, path: &str, open: &[String]) -> bool {
    if full == path { return true }
    let Some(p) = full.strip_suffix(path).and_then(|p| p.strip_suffix('.')) else { return false };
    open.iter().any(|o| if let Some(c) = o.strip_prefix('!') { c == p || c.strip_prefix(p).is_some_and(|r| r.starts_with('.')) } else { let o = o.trim_start_matches("_root_."); p == o || p.strip_suffix(o).is_some_and(|r| r.ends_with('.')) })
}

fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    let [tree, before, gone_f, table, lib, out] = &a[..] else { eprintln!("words TREE BEFORE GONE TABLE LIBRARY OUT"); std::process::exit(2) };
    let mut files = vec![]; find(tree, "", &mut files); files.retain(|f| f.1 != "Challenge.lean");
    if files.is_empty() { eprintln!("no files in {tree}"); std::process::exit(2) }
    let at: HashMap<String, usize> = files.iter().enumerate().map(|(i, f)| (f.1.clone(), i)).collect();
    let text = |p: &str| fs::read_to_string(p).unwrap_or_else(|e| { eprintln!("{p}: {e}"); std::process::exit(2) });
    const GONEFILE: usize = usize::MAX; const LIB: usize = usize::MAX - 1;
    let mut rows = HashSet::<(String, String)>::new();
    let mut gone = HashMap::<String, Vec<(String, usize)>>::new(); let mut goners = vec![];
    for l in text(gone_f).lines() { let mut c = l.split('\t'); let (f, n) = (c.next().unwrap(), c.next().unwrap_or("")); rows.insert((f.into(), n.into()));
        for n in n.split(' ').filter(|n| !n.is_empty()) { goners.push(f.to_string()); let i = at.get(f).copied().unwrap_or(GONEFILE); gone.entry(last(n).into()).or_default().push((n.into(), if i == GONEFILE { files.len() + goners.len() - 1 } else { i })) } }
    let seen: Vec<Seen> = par(&files, |_, (r, f)| see(&load(r, f), &gone));
    // places looked at once and harmless: KNOWN=file with lines `file<tab>word<tab>reason`
    let known: HashSet<(String, String)> = std::env::var("KNOWN").map(|k| text(&k)).unwrap_or_default().lines().filter_map(|l| { let mut c = l.split('\t'); Some((c.next()?.into(), c.next()?.into())) }).collect();
    let mut stay = HashMap::<&str, Vec<(&str, usize)>>::new();
    let (tt, lt) = (text(table), text(lib));
    for l in tt.lines() { let c: Vec<&str> = l.splitn(8, '\t').collect(); if c.len() < 6 || !c[5].split(' ').any(|n| gone.contains_key(last(n))) || rows.contains(&(c[1].into(), c[5].into())) { continue }
        if let Some(&i) = at.get(c[1]) { for n in c[5].split(' ').filter(|n| gone.contains_key(last(n))) { stay.entry(last(n)).or_default().push((n, i)) } } }
    for l in lt.lines() { if let Some(n) = l.split('\t').nth(1) { if gone.contains_key(last(n)) { stay.entry(last(n)).or_default().push((n, LIB)) } } }
    for (i, s) in seen.iter().enumerate() { for n in &s.gives { stay.entry(last(n)).or_default().push((n, i)) } }
    let asked: HashSet<&str> = seen.iter().flat_map(|s| &s.uses).filter_map(|u| u.more.as_deref()).collect();
    let mut pairs = HashSet::<&str>::new();
    let mut pair = |n: &'_ str| { let mut p: Option<usize> = None; let mut st = 0; for (i, c) in n.char_indices().chain([(n.len(), '.')]) { if c == '.' { if let Some(q) = p { if let Some(x) = asked.get(&n[q..i]) { pairs.insert(x); } } p = Some(st); st = i + 1 } } };
    for l in tt.lines() { let c: Vec<&str> = l.splitn(8, '\t').collect(); if c.len() > 5 && !rows.contains(&(c[1].into(), c[5].into())) { c[5].split(' ').for_each(&mut pair) } }
    lt.lines().filter_map(|l| l.split('\t').nth(1)).for_each(&mut pair); seen.iter().flat_map(|s| &s.gives).for_each(|n| pair(n));
    // imports now and before
    let path = |m: &str| at.get(&format!("{}.lean", m.replace('.', "/"))).copied();
    let now: Vec<Vec<usize>> = seen.iter().map(|s| s.imports.iter().filter_map(|m| path(m)).collect()).collect();
    let old: Vec<Vec<usize>> = par(&files, |_, (_, f)| { let t = fs::read_to_string(format!("{before}/{f}")).unwrap_or_default(); let e = t.find("\nimport ").map_or(0, |_| t.rfind("\nimport ").unwrap() + 1); let e = e + t[e..].find('\n').unwrap_or(0); read(&t[..e]).imports.iter().filter_map(|m| path(m)).collect() });
    let below = |g: &[Vec<usize>], h: &[Vec<usize>], i: usize| { let mut v = vec![false; files.len()]; let mut todo = vec![i]; v[i] = true; while let Some(j) = todo.pop() { for &n in g[j].iter().chain(&h[j]) { if !v[n] { v[n] = true; todo.push(n) } } } v };
    let none: Vec<Vec<usize>> = vec![vec![]; files.len()];
    let nums: Vec<usize> = (0..files.len()).collect();
    let atoms: HashSet<&str> = seen.iter().flat_map(|s| &s.atoms).map(|a| &a[..]).chain(["SL", "GL", "SU"]).collect(); // the last three: Mathlib
    let told: Vec<Vec<(&str, &Use, String)>> = par(&nums, |_, &i| {
        let (mut o, mut was, mut is) = (vec![], None::<Vec<bool>>, None::<Vec<bool>>);
        for u in &seen[i].uses {
            let d = &gone[&u.comp]; let empty = vec![]; let s = stay.get(&u.comp[..]).unwrap_or(&empty);
            let hit = |x: &&(String, usize)| !matches!(u.kind, 'f' | 'g') && fits(&x.0, &u.path, &u.open);
            let kind = match u.kind {
                _ if known.contains(&(files[i].1.clone(), u.path.clone())) => "known",
                'p' if atoms.contains(&u.path[..]) => "syntax",
                'n' => "named",
                'l' => if !d.iter().any(|x| hit(&x)) { "local" } else { let is = is.get_or_insert_with(|| below(&now, &none, i)); if s.iter().any(|x| (x.1 == LIB || is[x.1]) && fits(x.0, &u.path, &u.open)) { "stays" } else { "loud" } },
                _ if u.more.as_deref().is_some_and(|m| pairs.contains(m)) => "space",
                _ => {
                    let is = is.get_or_insert_with(|| below(&now, &none, i));
                    let vis = |j: usize| j == LIB || is[j];
                    if u.kind == 'p' && s.iter().any(|x| vis(x.1) && fits(x.0, &u.path, &u.open)) { "stays" }
                    else if u.kind == 'p' && d.iter().any(|x| hit(&x)) { "path" }
                    else if s.iter().any(|x| vis(x.1)) { "other" }
                    else if u.kind == 'f' { "field" } else { "none" }
                }
            };
            let mut who = d.iter().find(hit).or(d.first()).unwrap();
            let kind = if matches!(kind, "loud" | "path" | "field" | "none") {
                let was = was.get_or_insert_with(|| below(&now, &old, i));
                let saw = |x: &&(String, usize)| x.1 >= files.len() || was[x.1];
                match d.iter().filter(saw).find(|x| hit(x)).or_else(|| if matches!(kind, "loud" | "path") { None } else { d.iter().find(saw) }) { Some(w) => { who = w; kind } None => "apart" }
            } else { kind };
            o.push((kind, u, who.0.clone()));
        }
        o
    });
    let _ = fs::create_dir_all(out);
    let (mut n, mut lines, mut weak, mut bad) = (BTreeMap::<&str, usize>::new(), String::new(), String::new(), 0);
    for (i, t) in told.iter().enumerate() {
        let mut body = None::<Vec<String>>;
        for (kind, u, who) in t {
            *n.entry(kind).or_default() += u.lines.len();
            if !matches!(*kind, "loud" | "path" | "field" | "none") { continue }
            if *kind != "none" { bad += u.lines.len() }
            let b = body.get_or_insert_with(|| fs::read_to_string(format!("{}/{}", files[i].0, files[i].1)).unwrap().lines().map(String::from).collect());
            for line in &u.lines { *(if *kind == "none" { &mut weak } else { &mut lines }) += &format!("{kind}\t{}\t{}\t{}{}\t{who}\t\t{}\n", files[i].1, line, u.path, u.more.as_deref().map_or(String::new(), |m| format!("..{m}")), b[*line as usize - 1].trim().chars().take(200).collect::<String>()); }
        }
    }
    *n.entry("local").or_default() += seen.iter().map(|s| s.local).sum::<usize>();
    fs::write(format!("{out}/words.tsv"), lines).unwrap(); fs::write(format!("{out}/none.tsv"), weak).unwrap();
    println!("{} files, {} names went; words with such a last name: {}", files.len(), goners.len(), n.iter().map(|(k, v)| format!("{k} {v}")).collect::<Vec<_>>().join(", "));
    println!("told: {bad} ({out}/words.tsv)");
    std::process::exit((bad > 0) as i32)
}
