//! stay NOW BEFORE TABLE LIBRARY OUT [LIST]: does the text that stays still say a name that went? The text alone judges, not the list of deletions.
//! TABLE: declarations.tsv of BEFORE. A row of it is gone if its text name stood in BEFORE and stands nowhere in NOW; generated names follow their text name.
//! `ctx` (beside the declarations: variable, attribute, notation, local simp ..) and `body` (inside them): the word, as written, could mean a declaration this file
//! saw BEFORE and no longer sees, and it means nothing that it sees now. `noise`: was not to be seen before either, so the word means something else (a local name).
//! The other kinds (in-end, in-other, doc, mod, mutual, stray, import, empty) are those of kinds.rs. Exit 1 at any ctx, body, import, in-named (`x in` before `end NAME`).
#[path = "../../../export/src/source.rs"] #[allow(dead_code)] mod source;
#[path = "../../../export/src/text.rs"] #[allow(dead_code)] mod text;
use source::{Command, in_word};
use std::{collections::{HashMap, HashSet}, fs, io::Write};

const PRE: [&str; 11] = ["open", "set_option", "omit", "include", "variable", "attribute", "universe", "local", "scoped", "p2m_open", "p2m_open_scoped"];
const SCOPE: [&str; 14] = ["end", "namespace", "section", "variable", "open", "universe", "mutual", "set_option", "include", "omit", "export", "import", "p2m_open", "p2m_export"];
struct Tok<'a> { at: usize, s: &'a str }
fn toks(c: &str) -> Vec<Tok<'_>> {
    let (mut o, mut i) = (vec![], 0);
    while i < c.len() {
        let ch = c[i..].chars().next().unwrap();
        if ch.is_whitespace() { i += ch.len_utf8(); continue }
        if in_word(ch) && ch != '!' && ch != '?' || ch == '«' {
            let mut q = false;
            let n = c[i..].find(|x| { if x == '«' { q = true } let r = !(q || x == '»' || x == '.' || in_word(x)); if x == '»' { q = false } r }).unwrap_or(c.len() - i);
            let s = c[i..i + n].trim_end_matches('.'); o.push(Tok { at: i, s }); i += s.len();
        } else { let mut n = ch.len_utf8(); if c[i..].starts_with(":=") || c[i..].starts_with("=>") { n = 2 } o.push(Tok { at: i, s: &c[i..i + n] }); i += n }
    }
    o
}
fn id(s: &str) -> bool { s.starts_with(|c: char| (c.is_alphabetic() || c == '_' || c == '«') && c != 'λ') }
/// Offset of the command behind its `x in` prefixes, and whether there is a prefix.
fn body(code: &str) -> (usize, bool) {
    let (t, mut k, mut from) = (toks(code), 0, 0);
    loop {
        if k >= t.len() || !PRE.contains(&t[k].s) { break }
        let (mut d, mut j) = (0i32, k + 1);
        while j < t.len() { match t[j].s { "(" | "[" | "{" | "⦃" | "⟨" => d += 1, ")" | "]" | "}" | "⦄" | "⟩" => d -= 1, "in" if d == 0 => break, _ => {} } j += 1 }
        if j >= t.len() { break }
        k = j + 1; from = t.get(k).map_or(code.len(), |x| x.at);
    }
    (from, from > 0)
}
/// Names that a binder gives: `(a b : T)`, `fun a b`, ..; `lax`: also patterns.
fn bound<'a>(t: &[Tok<'a>], lax: bool, b: &mut HashSet<&'a str>) {
    for i in 0..t.len() {
        let start = matches!(t[i].s, "(" | "{" | "[" | "⦃") || lax && matches!(t[i].s, "fun" | "λ" | "∀" | "∃" | "∃!" | "⟨" | "," | "|" | "intro" | "intros" | "rintro" | "ext" | "have" | "let" | "set" | "obtain" | "with" | "∑" | "∏" | "⋃" | "⋂" | "⨆" | "⨅" | "∫" | "∀ᶠ" | "∂" | "·" | "case" | "next" | "suffices" | "generalize" | "using" | "rename_i" | "letI" | "haveI" | "where" | "!" | "funext" | "ᶠ" | "ᵐ" | ";" | "choose" | "rcases" | "lift" | "to" | "induction" | "cases" | "extends" | "∐" | "⨁" | "∃ᶠ" | "∫⁻" | "conv" | "enter" | "by_contra" | "by_cases" | "at" | "ofe");
        if !start { continue }
        let mut j = i + 1; while j < t.len() && (id(t[j].s) || t[j].s == "@") { j += 1 }
        let ends = t.get(j).map_or("", |x| x.s);
        if j > i + 1 && (ends == ":" || lax && matches!(ends, "," | "⟩" | "=>" | "↦" | ":=" | "|" | "∈" | "≠" | "<" | ">" | "≤" | "≥" | "⊆" | ")" | ";" | "" | "(" | "⟨" | "{" | "=" | "." | "·" | "in" | "∂")) { for x in &t[i + 1..j] { b.insert(x.s.split('.').next().unwrap()); } }
    }
}
struct Space { opens: Vec<(String, Option<Vec<(String, String)>>)>, len: usize }
fn main() {
    let a: Vec<String> = std::env::args().collect(); let (root, out) = (&a[1], &a[5]); let past = &a[2];
    let all: Vec<String> = fs::read_to_string(a.get(6).cloned().unwrap_or(format!("{root}/../all.txt"))).unwrap().lines().map(String::from).collect();
    let mut every: Vec<String> = vec![];
    fn walk(d: &str, r: &str, v: &mut Vec<String>) { for e in fs::read_dir(d).unwrap() { let e = e.unwrap(); let p = e.path().to_str().unwrap().to_string(); if fs::metadata(e.path()).unwrap().is_dir() { walk(&p, r, v) } else if p.ends_with(".lean") { v.push(p[r.len() + 1..].into()) } } }
    walk(root, root, &mut every); every.sort();
    let no: HashMap<&str, u32> = every.iter().enumerate().map(|(i, f)| (f.as_str(), i as u32)).collect();
    let tops: HashSet<&str> = every.iter().filter_map(|f| f.split('/').next()).collect();
    let read = |f: &str| source::read(f, fs::read_to_string(format!("{root}/{f}")).unwrap());
    let mut rows = std::io::BufWriter::new(fs::File::create(out).unwrap()); let mut count: HashMap<String, usize> = HashMap::new();
    // what went: names, and the lines of the old text they stood on
    let table = fs::read_to_string(&a[3]).unwrap(); let library = fs::read_to_string(&a[4]).unwrap();
    let t: Vec<[&str; 4]> = table.lines().filter_map(|l| { let p: Vec<&str> = l.split('\t').collect(); (p.len() > 5).then(|| [p[1], p[2], p[3], p[5]]) }).collect();
    let mut home: HashMap<String, Vec<u32>> = HashMap::new(); let mut gone: HashSet<String> = HashSet::new();
    // the text before: names and imports
    let mut olds: Vec<String> = vec![]; walk(past, past, &mut olds); olds.sort();
    let ono: HashMap<&str, u32> = olds.iter().enumerate().map(|(i, f)| (f.as_str(), i as u32)).collect();
    let mut oabove: Vec<Vec<u32>> = vec![vec![]; olds.len()]; let mut ohome: HashMap<String, Vec<u32>> = HashMap::new(); let mut otext: Vec<HashSet<String>> = vec![HashSet::new(); olds.len()];
    for (i, f) in olds.iter().enumerate() {
        let s = source::read(f, fs::read_to_string(format!("{past}/{f}")).unwrap());
        for m in &s.imports { if let Some(&n) = ono.get((m.replace('.', "/") + ".lean").as_str()) { oabove[i].push(n) } }
        for it in &s.items { for n in &it.names { ohome.entry(n.clone()).or_default().push(i as u32); otext[i].insert(n.clone()); } }
    }
    let lib: HashSet<&str> = library.lines().filter_map(|l| l.split('\t').nth(1)).collect();
    // what the text declares, and its imports
    let mut above: Vec<Vec<u32>> = vec![vec![]; every.len()];
    for (i, f) in every.iter().enumerate() {
        let s = read(f);
        for m in &s.imports { let g = m.replace('.', "/") + ".lean"; if let Some(&n) = no.get(g.as_str()) { above[i].push(n) } else if tops.contains(m.split('.').next().unwrap()) { writeln!(rows, "import\t{f}\t1\t{m}\t").unwrap(); *count.entry("import".into()).or_default() += 1; } }
        for it in &s.items {
            for n in &it.names { home.entry(n.clone()).or_default().push(i as u32); }
            let c = &s.text[it.start..it.end]; let c = c.trim_start();
            if c.starts_with("export ") || c.starts_with("p2m_export ") { let c: String = c.replace(['"', '(', ')'], " "); for n in c.split_whitespace().skip(2) { home.entry(if it.space.is_empty() { n.into() } else { format!("{}.{n}", it.space) }).or_default().push(i as u32); } }
        }
    }
    let mut groups: HashMap<[&str; 3], Vec<&str>> = HashMap::new(); for r in &t { groups.entry([r[0], r[1], r[2]]).or_default().push(r[3]) }
    let mut more: Vec<(String, Vec<u32>)> = vec![];
    for (k, ns) in &groups {
        let Some(&o) = ono.get(k[0]) else { continue };
        for n in ns { let v = ohome.entry(n.to_string()).or_default(); if !v.contains(&o) { v.push(o) } }
        let said: Vec<&&str> = ns.iter().filter(|n| otext[o as usize].contains(**n)).collect();
        let at: Vec<u32> = if said.is_empty() { no.get(k[0]).copied().into_iter().collect() } else { said.iter().filter_map(|n| home.get(**n)).flatten().copied().collect() };
        if at.is_empty() { gone.extend(ns.iter().map(|n| n.to_string())) } else { for n in ns { more.push((n.to_string(), at.clone())) } }
    }
    for (n, v) in more { home.entry(n).or_default().extend(v) }
    for n in ohome.keys() { if !home.contains_key(n) { gone.insert(n.clone()); } }
    // places read once and harmless: KNOWN=file with `file<tab>word<tab>reason`
    let known: HashSet<(String, String)> = std::env::var("KNOWN").map(|k| fs::read_to_string(k).unwrap()).unwrap_or_default().lines().filter_map(|l| { let mut c = l.split('\t'); Some((c.next()?.into(), c.next()?.into())) }).collect(); let known = &known;
    let jobs: usize = std::env::var("JOBS").ok().and_then(|j| j.parse().ok()).unwrap_or(1);
    let (all, no, ono, above, oabove, home, ohome, gone, lib, every, olds, read) = (&all, &no, &ono, &above, &oabove, &home, &ohome, &gone, &lib, &every, &olds, &read);
    let parts: Vec<(Vec<u8>, HashMap<String, usize>)> = std::thread::scope(|sc| { let hs: Vec<_> = (0..jobs).map(|part| sc.spawn(move || {
    let (mut rows, mut count) = (Vec::<u8>::new(), HashMap::<String, usize>::new());
    let mut ostamp = vec![0u32; olds.len()];
    let mut stamp = vec![0u32; every.len()]; let mut round = 0;
    for f in all.iter().skip(part).step_by(jobs) {
        let me = no[f.as_str()]; let s = read(f); round += 1; let mut oready = false; let ome = ono.get(f.as_str()).copied();
        let mut todo = vec![me]; stamp[me as usize] = round;
        while let Some(x) = todo.pop() { for &y in &above[x as usize] { if stamp[y as usize] != round { stamp[y as usize] = round; todo.push(y) } } }
        let line = |at: usize| s.text[..at].matches('\n').count() + 1; let show = |at: usize| s.text[at..].lines().next().unwrap_or("").chars().take(160).collect::<String>();
        let mut tell = |k: &str, at: usize, what: &str| { let k = if matches!(k, "ctx" | "body") && known.contains(&(f.clone(), what.split(' ').next().unwrap().to_string())) { "known" } else { k }; *count.entry(k.into()).or_default() += 1; writeln!(rows, "{k}\t{f}\t{}\t{what}\t{}", line(at), show(at)).unwrap(); };
        let mut vars: HashSet<&str> = HashSet::new(); let mut spaces = vec![Space { opens: vec![], len: 0 }]; let (mut decls, mut cmds) = (0, 0); let mut mutual: Vec<(usize, usize)> = vec![]; let mut before = String::new();
        for it in &s.items { let c = &s.code[it.start..it.end]; if toks(&c[body(c).0..]).first().is_some_and(|t| t.s == "variable") { bound(&toks(c), false, &mut vars) } }
        for it in &s.items {
            let code = &s.code[it.start..it.end]; let (b, pre) = body(code); let ts = toks(code);
            let rest: Vec<&Tok> = ts.iter().filter(|t| t.at >= b).collect(); let mut m = 0; let mut attr = false;
            while m < rest.len() { if rest[m].s == "@" && rest.get(m + 1).is_some_and(|x| x.s == "[") { attr = true; let mut d = 0; m += 1; while m < rest.len() { match rest[m].s { "[" | "(" | "{" => d += 1, "]" | ")" | "}" => d -= 1, _ => {} } m += 1; if d == 0 { break } } } else if matches!(rest[m].s, "private" | "protected" | "noncomputable" | "public" | "nonrec" | "partial" | "unsafe" | "meta" | "local" | "scoped") { if rest[m].s != "noncomputable" && rest[m].s != "public" && rest[m].s != "meta" && rest[m].s != "local" && rest[m].s != "scoped" { attr = true } m += 1 } else { break } }
            let head = rest.get(m).map_or("", |x| x.s); let scope = head.is_empty() || SCOPE.contains(&head);
            if pre && (head.is_empty() || head == "end") { tell(if rest.get(m + 1).is_some_and(|x| id(x.s)) { "in-named" } else { "in-end" }, it.start, head) }
            if pre && scope && !matches!(head, "" | "end" | "section" | "variable") { tell("in-other", it.start, head) }
            if s.text[it.start..].trim_start().starts_with("/--") && scope { tell("doc", it.start, head) }
            if attr && scope && !matches!(head, "open") { tell("mod", it.start, head) }
            let real = !(matches!(it.command, Command::Context)); if real { decls += 1 } else if head != "import" && head != "module" && head != "public" { cmds += 1 }
            if !it.names.is_empty() || real { if let Some(l) = mutual.last_mut() { l.1 += 1 } }
            match head {
                "mutual" => { mutual.push((it.start, 0)); }
                "end" if before == "mutual" || mutual.last().is_some_and(|_| spaces.last().is_some_and(|x| x.len == usize::MAX)) => { if let Some((at, n)) = mutual.pop() && n < 2 { tell("mutual", at, &n.to_string()) } }
                _ => {}
            }
            // words behind a command that is complete
            if matches!(head, "end" | "section" | "namespace" | "mutual") {
                let arg = rest.get(m + 1).filter(|x| id(x.s) && !code[rest[m].at..x.at].contains('\n')); let k = m + 1 + arg.is_some() as usize;
                if let Some(x) = rest.get(k) { tell("stray", it.start + x.at, x.s) }
            } else if !real && !matches!(head, "import" | "module" | "public" | "") && !head.starts_with('#') {
                if let Some(x) = rest.iter().skip(m + 1).find(|x| (it.start + x.at == 0 || s.code.as_bytes()[it.start + x.at - 1] == b'\n') && id(x.s)) { tell("stray", it.start + x.at, x.s) }
            }
            // scopes and what is open in them
            let note = |spaces: &mut Vec<Space>, from: usize, to: usize| {
                let c = s.text[it.start + from..it.start + to].replace('"', " "); let t = toks(&c); let mut j = 1; let mut last = String::new();
                if t.first().is_none_or(|x| !matches!(x.s, "open" | "p2m_open" | "p2m_open_scoped")) || t.get(1).is_some_and(|x| x.s == "scoped") { return }
                while j < t.len() && t[j].s != "in" {
                    if t[j].s == "(" { let (mut v, mut n) = (vec![], j + 1); while n < t.len() && t[n].s != ")" { v.push((t[n].s.to_string(), t[n].s.to_string())); n += 1 } if let Some(o) = spaces.last_mut().unwrap().opens.last_mut() { o.1 = Some(v) } j = n + 1; continue }
                    if matches!(t[j].s, "hiding" | "renaming") { break }
                    if id(t[j].s) { last.clear(); last.push_str(t[j].s); spaces.last_mut().unwrap().opens.push((last.clone(), None)) }
                    j += 1
                }
            };
            let mark = spaces.last().unwrap().opens.len();
            if pre { for x in ts.iter().filter(|x| x.at < b && matches!(x.s, "open" | "p2m_open" | "p2m_open_scoped")) { note(&mut spaces, x.at, b) } } else if m == 0 { note(&mut spaces, b, code.len()) }
            match head {
                "namespace" | "section" => { let n = rest.get(m + 1).filter(|x| id(x.s) && !code[rest[m].at..x.at].contains('\n')).map_or(1, |x| x.s.split('.').count()); for _ in 0..n { spaces.push(Space { opens: vec![], len: 0 }) } }
                "mutual" => spaces.push(Space { opens: vec![], len: usize::MAX }),
                "end" => { let n = rest.get(m + 1).filter(|x| id(x.s) && !code[rest[m].at..x.at].contains('\n')).map_or(1, |x| x.s.split('.').count()); for _ in 0..n { if spaces.len() > 1 { spaces.pop(); } } }
                _ => {}
            }
            before = head.into();
            if head.contains("open") || head.contains("export") { // `open N (a b)`: a and b are names of N
                let mut sp = String::new(); let mut inside = false;
                for x in &rest { match x.s { "(" => inside = true, ")" => inside = false, w if id(w) && !inside => sp = w.into(), w if id(w) => {
                    let mut all = vec![format!("{sp}.{w}")]; let mut p = String::new(); for y in it.space.split('.').filter(|y| !y.is_empty()) { if !p.is_empty() { p.push('.') } p.push_str(y); all.push(format!("{p}.{sp}.{w}")) }
                    let sees = |n: &String| lib.contains(n.as_str()) || home.get(n).is_some_and(|v| v.iter().any(|&h| stamp[h as usize] == round));
                    if !all.iter().any(sees) && let Some(o) = all.iter().find(|n| gone.contains(*n)) { tell("ctx", it.start + x.at, &format!("{w} {o}")) } } _ => {} } }
                continue }
            if matches!(head, "end" | "namespace" | "section" | "import" | "module" | "public" | "") { continue }
            // names
            let mut mine: HashSet<&str> = vars.clone(); bound(&ts, real && it.command != Command::Meta, &mut mine);
            let mut around = vec![String::new()]; { let mut p = String::new(); for x in it.space.split('.').filter(|x| !x.is_empty()) { if !p.is_empty() { p.push('.') } p.push_str(x); around.push(p.clone()) } }
            // names of declarations open their own namespace as well
            for n in &it.names { let mut p = n.as_str(); while let Some((q, _)) = p.rsplit_once('.') { around.push(q.into()); p = q } }
            let mut seen: HashSet<&str> = HashSet::new();
            for (k, x) in ts.iter().enumerate() {
                if k > 0 && id(x.s) && !x.s.contains('.') && code[..x.at].trim_end_matches([' ', '\t']).ends_with('\n') { let mut j = k + 1; while j < ts.len() && id(ts[j].s) { j += 1 } if ts.get(j).is_some_and(|y| y.s == ":=" || y.s == ":" && j == k + 1) { continue } }
                if !id(x.s) || k > 0 && matches!(ts[k - 1].s, "." | "·.") && ts[k - 1].at + 1 == x.at || ts.get(k + 1).is_some_and(|y| y.s == ":=") || mine.contains(x.s.split('.').next().unwrap()) || !seen.insert(x.s) || it.names.iter().any(|n| n.ends_with(x.s)) { continue }
                let (mut old, mut now) = (None::<String>, false); let mut hits: Vec<String> = vec![]; let mut p = x.s.trim_start_matches("_root_.");
                loop {
                    let mut ask = |n: String| { if home.get(&n).is_some_and(|v| v.iter().any(|&h| stamp[h as usize] == round)) || lib.contains(n.as_str()) { now = true } else if gone.contains(&n) || home.contains_key(&n) { if old.is_none() { old = Some(n.clone()) } hits.push(n) } };
                    for a in &around { ask(if a.is_empty() { p.into() } else { format!("{a}.{p}") }) }
                    for o in spaces.iter().flat_map(|s| &s.opens) { if o.1.as_ref().is_some_and(|v| !v.iter().any(|y| p == y.1 || p.strip_prefix(y.1.as_str()).is_some_and(|r| r.starts_with('.')))) { continue } for a in &around { ask(if a.is_empty() { format!("{}.{p}", o.0) } else { format!("{a}.{}.{p}", o.0) }) } }
                    let Some((q, _)) = p.rsplit_once('.') else { break }; p = q;
                }
                if let (Some(o), false) = (old, now) {
                    if let Some(m) = ome && !oready { oready = true; let mut todo = vec![m]; ostamp[m as usize] = round; while let Some(x) = todo.pop() { for &y in &oabove[x as usize] { if ostamp[y as usize] != round { ostamp[y as usize] = round; todo.push(y) } } } }
                    let was = hits.into_iter().find(|n| ome.is_none() || ohome.get(n).is_some_and(|v| v.iter().any(|&h| ostamp[h as usize] == round)));
                    match was { Some(o) => tell(if real { "body" } else { "ctx" }, it.start + x.at, &format!("{} {o}{}", x.s, if gone.contains(&o) { "" } else { " (elsewhere)" })), None => tell("noise", it.start + x.at, &format!("{} {o}", x.s)) }
                }
            }
            if pre { spaces.last_mut().unwrap().opens.truncate(mark) }
        }
        if decls == 0 && cmds > 0 { tell("empty", 0, "") }
    }
    (rows, count) })).collect(); hs.into_iter().map(|h| h.join().unwrap()).collect() });
    for (r, c) in parts { rows.write_all(&r).unwrap(); for (k, n) in c { *count.entry(k).or_default() += n } }
    let mut c: Vec<_> = count.into_iter().collect(); c.sort(); println!("{} files; {}", all.len(), c.iter().map(|x| format!("{} {}", x.0, x.1)).collect::<Vec<_>>().join(", "));
    if c.iter().any(|x| matches!(x.0.as_str(), "ctx" | "body" | "import" | "in-named")) { rows.flush().unwrap(); std::process::exit(1) }
}
