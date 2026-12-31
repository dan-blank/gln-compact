// The reader of `opens` and `words`: tokens, scopes, namespaces, imports. Text only; it shares no rule with `auto` or `export`, so that it can judge them.
use std::{collections::{HashMap, HashSet}, fs, sync::atomic::{AtomicUsize, Ordering}};

#[derive(Clone, Copy, PartialEq, Debug)]
enum K { Id, Sym, Str }
struct Tok<'a> { k: K, s: &'a str, line: u32, col: u32, first: bool }

fn start(c: char) -> bool { c.is_alphabetic() || c == '_' || c == '«' }
fn rest(c: char) -> bool { c.is_alphanumeric() || "_'!?".contains(c) }

fn lex(t: &str) -> Vec<Tok<'_>> {
    let (b, mut i, mut line, mut bol, mut fresh, mut out) = (t.as_bytes(), 0, 1u32, 0usize, true, Vec::with_capacity(t.len() / 5));
    macro_rules! skip { ($e:expr) => {{ let e: usize = $e; for k in i..e.min(b.len()) { if b[k] == b'\n' { line += 1; bol = k + 1; fresh = true } } i = e.min(b.len()); let _ = fresh; }} }
    while i < b.len() {
        let r = &b[i..];
        if r[0] == b'\n' { skip!(i + 1); continue }
        if r[0].is_ascii_whitespace() { i += 1; continue }
        if r.starts_with(b"/-") {
            let (mut d, mut j) = (1, i + 2);
            while d > 0 && j < b.len() { if b[j..].starts_with(b"/-") { d += 1; j += 2 } else if b[j..].starts_with(b"-/") { d -= 1; j += 2 } else { j += 1 } }
            skip!(j); continue
        }
        if r.starts_with(b"--") { i += r.iter().position(|&c| c == b'\n').unwrap_or(r.len()); continue }
        let (l0, c0, f0) = (line, (i - bol) as u32, fresh);
        fresh = false;
        if r[0] == b'r' && (r.get(1) == Some(&b'"') || r.get(1) == Some(&b'#')) {
            let n = r[1..].iter().take_while(|&&c| c == b'#').count();
            if r.get(1 + n) == Some(&b'"') {
                let end = format!("\"{}", "#".repeat(n));
                let j = t[i + 2 + n..].find(&end).map_or(b.len(), |k| i + 2 + n + k + end.len());
                skip!(j); fresh = false; continue
            }
        }
        if r[0] == b'"' {
            let mut j = 1;
            while j < r.len() && r[j] != b'"' { j += if r[j] == b'\\' { 2 } else { 1 } }
            let j = j.min(r.len());
            out.push(Tok { k: K::Str, s: t.get(i + 1..i + j).unwrap_or(""), line: l0, col: c0, first: f0 });
            skip!(i + j + 1); fresh = false; continue
        }
        let c = t[i..].chars().next().unwrap();
        if c == '\'' { // a character: 'x' or '\n', '\x41', '\''
            let mut it = t[i + 1..].char_indices();
            if let Some((_, a)) = it.next() {
                if a == '\\' { if let Some(k) = t[i + 3.min(r.len())..].find('\'').filter(|&k| k < 8) { i += 3 + k + 1; continue } }
                else if let Some((k, '\'')) = it.next() { let e = i + 1 + k + 1; skip!(e); continue }
            }
            i += 1; continue
        }
        if start(c) {
            let mut j = i;
            loop {
                let d = t[j..].chars().next();
                if d == Some('«') { j += t[j..].find('»').map_or(t.len() - j, |k| k + '»'.len_utf8()) }
                else { j += t[j..].find(|c| !rest(c)).unwrap_or(t.len() - j) }
                if t[j..].starts_with('.') && t[j + 1..].chars().next().is_some_and(start) { j += 1 } else { break }
            }
            out.push(Tok { k: K::Id, s: &t[i..j], line: l0, col: c0, first: f0 });
            i = j; continue
        }
        if c.is_ascii_digit() { i += t[i..].find(|c| !rest(c) && c != '.').unwrap_or(t.len() - i); continue } // also h.2.open
        out.push(Tok { k: K::Sym, s: &t[i..i + c.len_utf8()], line: l0, col: c0, first: f0 });
        i += c.len_utf8();
    }
    out
}

#[derive(Debug)]
enum Ev {
    Space(String), Section(usize), End(usize),
    /// Name as written, and whether its own name is a namespace too.
    Decl(String, bool),
    /// Another name for something, in the namespace around it (false) or full (true).
    Alias(String, bool), AllOf(String),
    Known(String),
    Open { line: u32, simple: bool, scoped: bool, within: bool, names: Vec<String>, ids: Vec<String>, export: bool },
    /// p2m_open: full names, never an error.
    Quoted { names: Vec<String>, within: bool },
    /// A command begins in column 0 that is not behind an `in`: what was opened `in` ends.
    Fresh,
}

const DECL: [&str; 18] = ["theorem", "lemma", "def", "abbrev", "instance", "structure", "class", "inductive", "coinductive", "opaque", "axiom", "alias", "irreducible_def", "initialize", "builtin_initialize", "register_option", "register_builtin_option", "register_simp_attr"];
const WORDS: [&str; 24] = ["in", "variable", "noncomputable", "section", "namespace", "set_option", "private", "open", "end", "mutual", "universe", "attribute", "protected", "local", "scoped", "public", "meta", "example", "include", "omit", "export", "notation", "macro", "syntax"];

struct File { imports: Vec<String>, evs: Vec<Ev> }

fn clean(n: &str) -> String { n.replace(['«', '»'], "") }

fn read(t: &str) -> File {
    let k = lex(t);
    let (mut imports, mut evs, mut i, mut prelude) = (vec![], vec![], 0, false);
    while i < k.len() { // the head
        match k[i].s {
            "module" | "public" | "meta" => i += 1,
            "prelude" => { prelude = true; i += 1 }
            "import" => { i += 1; if k.get(i).is_some_and(|x| x.s == "all") { i += 1 } if let Some(x) = k.get(i) { imports.push(clean(x.s)); i += 1 } }
            _ => break,
        }
    }
    if !prelude { imports.push("Init".into()) }
    let word = |x: &Tok| x.k == K::Id && (DECL.contains(&x.s) || WORDS.contains(&x.s));
    let sym = |j: usize, s: &str| k.get(j).is_some_and(|x| x.k == K::Sym && x.s == s);
    let mut quote = 0; // inside a quotation `( ... )
    while i < k.len() {
        let x = &k[i];
        let before = i.checked_sub(1).map_or("", |j| k[j].s);
        if x.first && x.col == 0 && before != "in" { evs.push(Ev::Fresh) }
        if quote > 0 { if x.k == K::Sym { if x.s == "(" { quote += 1 } else if x.s == ")" { quote -= 1 } } i += 1; continue }
        if x.k == K::Sym && x.s == "`" && sym(i + 1, "(") { quote = 1; i += 2; continue }
        // `to_additive A.b`, and the like, in attributes
        if x.k == K::Id && matches!(x.s, "to_additive" | "to_dual") {
            let mut j = i + 1;
            while j < k.len() && !(k[j].k == K::Sym && (k[j].s == "]" || k[j].s == ",")) && j < i + 14 {
                if k[j].k == K::Id && !matches!(k[j].s, "attr" | "existing" | "self" | "reorder" | "simp") { evs.push(Ev::Decl(clean(k[j].s), false)); evs.push(Ev::Decl(format!("_root_.{}", clean(k[j].s)), false)) }
                j += 1;
            }
            i += 1; continue
        }
        if x.k != K::Id { i += 1; continue }
        // a name on the same line, or further right on the next
        let name = |j: usize| k.get(j).filter(|y| y.k == K::Id && !word(y) && (y.line == x.line || y.col > x.col));
        match x.s {
            "namespace" => if let Some(n) = name(i + 1) { evs.push(Ev::Space(clean(n.s))); i += 1 },
            "with_weak_namespace" => if let Some(n) = name(i + 1) { evs.push(Ev::Known(clean(n.s))) },
            // `scoped[X] notation` of Mathlib makes the namespace X
            "scoped" if sym(i + 1, "[") && sym(i + 3, "]") => evs.push(Ev::Known(clean(k[i + 2].s))),
            "section" => { let n = name(i + 1); evs.push(Ev::Section(n.map_or(1, |n| n.s.split('.').count()))); i += n.is_some() as usize }
            "mutual" => evs.push(Ev::Section(1)),
            "end" => { let n = name(i + 1); evs.push(Ev::End(n.map_or(1, |n| n.s.split('.').count()))); i += n.is_some() as usize }
            "p2m_ns" => if let Some(y) = k.get(i + 1).filter(|y| y.k == K::Str) { evs.push(Ev::Known(y.s.into())) },
            "p2m_open" => if let Some(y) = k.get(i + 1).filter(|y| y.k == K::Str) {
                evs.push(Ev::Quoted { names: y.s.split(' ').filter(|w| !w.is_empty()).map(|w| w.split('~').next().unwrap().into()).collect(), within: k.get(i + 2).is_some_and(|z| z.s == "in") })
            },
            "p2m_export" => if let Some(y) = k.get(i + 2).filter(|y| y.k == K::Str) { y.s.split(' ').filter(|w| !w.is_empty()).for_each(|w| evs.push(Ev::Alias(w.into(), false))) },
            "p2m_export_all" => if let Some(y) = k.get(i + 2).filter(|y| y.k == K::Str) { evs.push(Ev::AllOf(y.s.into())) },
            "p2m_alias" => if let Some(y) = k.get(i + 1).filter(|y| y.k == K::Str) { evs.push(Ev::Alias(y.s.into(), true)) },
            "open" | "export" if k.get(i + 1).is_some_and(|y| y.s != "private") => {
                let mut j = i + 1;
                let near = |j: usize| k.get(j).filter(|y| y.k == K::Id && !word(y) && y.col > x.col || y.k == K::Id && !word(y) && y.line == x.line);
                let scoped = k[j].s == "scoped";
                if scoped { j += 1 }
                let (mut names, mut ids, mut simple) = (vec![], vec![], true);
                while let Some(y) = near(j) {
                    if matches!(y.s, "hiding" | "renaming") && !names.is_empty() { break }
                    names.push(clean(y.s)); j += 1
                }
                if names.is_empty() { i += 1; continue }
                if names.len() == 1 && !scoped {
                    if sym(j, "(") && k[j].line == k[j - 1].line { // `open X (a b)`; not `open X in (..)`
                        simple = false; j += 1;
                        while k.get(j).is_some_and(|y| y.k == K::Id) { ids.push(clean(k[j].s)); j += 1 }
                    } else if k.get(j).is_some_and(|y| y.s == "hiding") {
                        j += 1; while let Some(y) = near(j) { ids.push(clean(y.s)); j += 1 }
                    } else if k.get(j).is_some_and(|y| y.s == "renaming") {
                        simple = false; j += 1;
                        while let Some(y) = near(j) {
                            ids.push(clean(y.s)); j += 1;
                            while k.get(j).is_some_and(|y| y.k == K::Sym && matches!(y.s, "→" | "-" | ">")) { j += 1 }
                            j += 1;
                            if sym(j, ",") { j += 1 } else { break }
                        }
                    }
                }
                let within = k.get(j).is_some_and(|y| y.s == "in");
                evs.push(Ev::Open { line: x.line, simple, scoped, within, names, ids, export: x.s == "export" });
                i = j; continue
            }
            w if DECL.contains(&w) && before != "deriving" => {
                let mut j = i + 1;
                let own = matches!(w, "structure" | "class" | "inductive" | "coinductive");
                while k.get(j).is_some_and(|y| matches!(y.s, "inductive" | "abbrev")) { j += 1 }
                while sym(j, "(") { let mut d = 0; while j < k.len() { if sym(j, "(") { d += 1 } else if sym(j, ")") { d -= 1 } j += 1; if d == 0 { break } } } // (priority := low)
                if w == "alias" && sym(j, "⟨") { while j < k.len() && !sym(j, "⟩") { if k[j].k == K::Id { evs.push(Ev::Decl(clean(k[j].s), false)) } j += 1 } }
                else if let Some(n) = k.get(j).filter(|y| y.k == K::Id && !word(y)) { evs.push(Ev::Decl(clean(n.s), own)); j += 1 }
                i = j; continue
            }
            _ => {}
        }
        i += 1;
    }
    File { imports, evs }
}

/// The namespaces around, the opened ones, and what a walk through the commands of a file meets.
#[derive(Default)]
struct Walk { stack: Vec<(Option<String>, usize)>, opens: Vec<String>, temp: Vec<String> }

impl Walk {
    fn cur(&self) -> String { self.stack.iter().filter_map(|s| s.0.as_deref()).collect::<Vec<_>>().join(".") }
    fn full(&self, n: &str) -> String {
        if let Some(r) = n.strip_prefix("_root_.") { return r.into() }
        let c = self.cur();
        if c.is_empty() { n.into() } else { format!("{c}.{n}") }
    }
    /// Scopes; and the names that it makes: (name, is it a namespace, only perhaps).
    fn step(&mut self, e: &Ev, give: &mut dyn FnMut(&str, char)) {
        match e {
            Ev::Fresh => self.temp.clear(),
            Ev::Space(n) => { for p in n.split('.') { self.stack.push((Some(p.into()), self.opens.len())); give(&self.cur(), 'n') } }
            Ev::Section(n) => (0..*n).for_each(|_| self.stack.push((None, self.opens.len()))),
            Ev::End(n) => (0..*n).for_each(|_| if let Some((_, k)) = self.stack.pop() { self.opens.truncate(k) }),
            Ev::Known(n) => give(n, 'n'),
            Ev::Alias(n, full) => give(&if *full { n.clone() } else { self.full(n) }, '='),
            Ev::AllOf(n) => give(&self.full(n), 'a'),
            Ev::Decl(n, own) => {
                let f = self.full(n);
                give(&f, '=');
                if *own { give(&f, 'n'); give(&f, 't') } else { give(&f, 'm') }
                let mut p = &f[..];
                if !p.rsplit('.').next().unwrap().starts_with('_') { while let Some((q, _)) = p.rsplit_once('.') { give(q, 'n'); p = q } }
            }
            Ev::Open { .. } | Ev::Quoted { .. } => {}
        }
    }
}

fn tails(n: &str) -> impl Iterator<Item = &str> { std::iter::successors(Some(n), |n| n.split_once('.').map(|x| x.1)) }

fn par<T: Sync, R: Send>(xs: &[T], f: impl Fn(usize, &T) -> R + Sync) -> Vec<R> {
    let n = std::env::var("JOBS").ok().and_then(|x| x.parse().ok()).unwrap_or(4);
    let at = AtomicUsize::new(0);
    let mut out: Vec<(usize, R)> = std::thread::scope(|s| {
        let h: Vec<_> = (0..n).map(|_| s.spawn(|| { let mut o = vec![]; loop { let i = at.fetch_add(1, Ordering::Relaxed); if i >= xs.len() { return o } o.push((i, f(i, &xs[i]))) } })).collect();
        h.into_iter().flat_map(|h| h.join().unwrap()).collect()
    });
    out.sort_by_key(|x| x.0);
    out.into_iter().map(|x| x.1).collect()
}

fn find(root: &str, at: &str, out: &mut Vec<(String, String)>) {
    for f in fs::read_dir(format!("{root}/{at}")).into_iter().flatten().flatten() {
        let n = f.file_name().to_string_lossy().into_owned();
        if n.starts_with('.') || n == "build" && at.is_empty() { continue }
        let p = if at.is_empty() { n.clone() } else { format!("{at}/{n}") };
        let ty = fs::metadata(f.path()).unwrap();
        if ty.is_dir() { if !["auto", "export"].iter().all(|t| fs::exists(format!("{root}/{p}/{t}/build.sh")).unwrap_or(false)) { find(root, &p, out) } } else if n.ends_with(".lean") { out.push((root.into(), p)) }
    }
}

/// A file that cannot be read is no empty file: exit 2.
fn load(root: &str, f: &str) -> String { fs::read_to_string(format!("{root}/{f}")).unwrap_or_else(|e| { eprintln!("not read: {root}/{f}: {e}"); std::process::exit(2) }) }
