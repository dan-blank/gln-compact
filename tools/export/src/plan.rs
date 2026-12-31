//! Checks a finished plan against the terms of the export: the rule of `proof/Plan.lean`, and two rules
//! about places that terms do not show: a proof under a new name must not mean itself, and nothing may stand before what it uses.
//! It shares no code with the planner. Deletions, files (`IMPORTS`) and frozen theorems (`FROZEN`) since 31 Dec. Not checked here: what only a compile sees.
use crate::Res;
use crate::conv::Conv;
use crate::equal::Cited;
use crate::facts::{Map, Same, Walk, numbers};
use crate::line::Kind;
use crate::pack::Pack;
use std::collections::{HashMap, HashSet};
use std::io::Write as _;
use std::path::Path;

/// `Into(a, b)`: b stands for a. `Cites(a, b)`: the proof of a is now b. `Named(a, p)`: a has the proof of p, which is gone; a stands at the place of p.
#[derive(Clone, Copy)]
enum Row { Into(u32, u32), Cites(u32, u32), Named(u32, u32) }

fn public(s: &str) -> &str { s.strip_prefix("_private.").and_then(|r| r.split_once(".0.")).map_or(s, |x| x.1) }
fn module(file: &str) -> String { file.strip_suffix(".lean").unwrap_or(file).replace('/', ".") }

/// `base`: plans carried out already. GRAPH also has `declarations.tsv`: file, line and status of what the text declares.
/// OUT gets a line per refused row: cause, row, file, detail; OUT.edges: which file needs which only since the plan.
pub fn plan(dir: &Path, graph: &Path, base: &[&str], last: &str, out: &str) -> Res {
    let (pack, cited) = (&Pack::open(dir)?, Cited::open(graph)?);
    let by_name = &numbers(pack)?;
    let n = pack.decls();
    let names: Vec<String> = (0..n).map(|i| pack.name(pack.decl(i).name)).collect();
    let id: HashMap<&str, u32> = names.iter().enumerate().map(|(i, s)| (s.as_str(), i as u32)).collect();
    let mut hidden: HashMap<&str, Vec<u32>> = HashMap::new();
    names.iter().enumerate().filter(|x| x.1.starts_with("_private.")).for_each(|(i, s)| hidden.entry(public(s)).or_default().push(i as u32));
    let find = |s: &str, files: &str| -> Option<u32> {
        let private = files.split([' ', '\t']).filter(|f| !f.is_empty()).find_map(|f| id.get(format!("_private.{}.0.{s}", module(f)).as_str()));
        private.or_else(|| id.get(s)).copied().or_else(|| hidden.get(s).filter(|v| v.len() == 1).map(|v| v[0]))
    };
    // The kept one may be private and have the same public name as the one that goes: never take that one. If several are left: one from the files of the row,
    // of these the first that says the same.
    let other = |s: &str, not: Option<u32>, files: &str| -> Option<u32> {
        let mut all: Vec<u32> = id.get(s).into_iter().chain(hidden.get(s).into_iter().flatten()).copied().filter(|&i| Some(i) != not).collect();
        let near: Vec<String> = files.split(' ').filter(|f| !f.is_empty()).map(|f| format!("_private.{}.0.", module(f))).collect();
        let none = Same::default();
        let says = |i: u32| { let d = pack.decl(i); let mut w = Walk::new(pack, by_name, &none); w.term(d.ty).ok().map(|t| t.0) };
        let ours = not.filter(|_| all.len() > 1).and_then(says);
        if all.len() > 1 { all.sort_by_key(|&i| (!(names[i as usize] == s || near.iter().any(|m| names[i as usize].starts_with(m.as_str()))), says(i) != ours, i)) }
        all.first().copied()
    };
    // where the text declares what: a private name counts per file
    let text = std::fs::read_to_string(graph.join("declarations.tsv"))?;
    let (mut place, mut told, mut files): (Vec<Option<(u32, u32)>>, HashMap<&str, &str>, HashMap<&str, u32>) = (vec![None; n as usize], HashMap::new(), HashMap::new());
    for line in text.lines() {
        let w: Vec<&str> = line.splitn(8, '\t').collect();
        let k = files.len() as u32;
        let f = *files.entry(w[1]).or_insert(k);
        told.insert(w[5], w[6]);
        if let (Some(i), Ok(l)) = (find(w[5], w[1]), w[2].parse()) { place[i as usize].get_or_insert((f, l)); }
    }
    // what Lean makes for `foo` stands where `foo` does
    let owner: Vec<u32> = (0..n).map(|i| {
        let s = &names[i as usize];
        if place[i as usize].is_some() { return i }
        s.rmatch_indices('.').filter_map(|(dot, _)| id.get(&s[..dot])).find(|&&p| place[p as usize].is_some()).map_or(i, |&p| p)
    }).collect();
    for i in 0..n as usize { place[i] = place[owner[i] as usize] }

    let mut first: Vec<u32> = (0..n).collect();
    let (mut bad, mut rows, mut asked): (Vec<(&str, String, String)>, Vec<(Row, String, bool)>, usize) = (vec![], vec![], 0);
    let mut lost: HashMap<String, u32> = HashMap::new();
    // what each row takes: plan, constant, does it go; for `twice`
    let mut took: Vec<(usize, u32, bool, String)> = vec![];
    let (mut drop, mut drops) = (vec![false; n as usize], 0);
    for (k, file) in base.iter().chain([&last]).enumerate() {
        let mut wrappers = vec![];
        for line in std::fs::read_to_string(file)?.lines() {
            let w: Vec<&str> = line.split('\t').collect();
            if w.get(6).is_some_and(|h| !h.is_empty()) { continue }
            let (now, text) = (k == base.len(), format!("{}\t{}", w[0], w[1]));
            asked += now as usize;
            let (a, b, merge) = if let Some((a, b)) = w[0].split_once(" -> ") { (a, Some(b), true) } else if let Some(a) = w[0].strip_suffix(" := its proof") { (a, None, false) }
                else if let Some((a, b)) = w[0].split_once(" := @") { (a, Some(b), false) } else if !w[0].contains(' ') {
                    // a deletion: the bare name; what the export lacks no final theorem uses
                    drops += now as usize;
                    if let Some(i) = find(w[0], w[1]) { drop[i as usize] = true; took.push((k, i, true, w[0].to_string())) }
                    else if now && !told.contains_key(w[0]) { bad.push(("unknown", text, format!("{}: not in the text", w[0]))) }
                    continue
                } else { bad.push(("row-not-understood", text, String::new())); continue };
            // `foo foo_assoc -> bar bar_assoc`: the first names count, the others are made from them by Lean
            let (a, b) = (a.split(' ').next().unwrap_or(a), b.map(|b| b.split(' ').next().unwrap_or(b)));
            let x = find(a, w[1]);
            let y = b.map(|b| other(b, x, w.get(7).unwrap_or(&"")));
            // `X -> X` keeps nothing, and a theorem cannot cite itself; "not exported" would sound harmless
            if b == Some(a) && y == Some(None) && x.is_some() { if now { bad.push(("itself", text, String::new())) } continue }
            // a name is there, or the text has it and the final theorems do not use it, or it is unknown
            let absent: Vec<&str> = [(Some(a), Some(x)), (b, y)].into_iter().filter_map(|(s, f)| s.filter(|_| f == Some(None))).collect();
            if !absent.is_empty() {
                // the kept one has no terms here: all that go into it are still one constant, the first of them stands for it
                if let (Some(a), Some(None), true) = (x, y, merge) { let r = *lost.entry(b.unwrap_or("").to_string()).or_insert(a); if r != a { first[a as usize] = r } }
                let unknown: Vec<&&str> = absent.iter().filter(|s| !told.contains_key(**s) && !s.contains(".inst")).collect();
                if now { bad.push((if !unknown.is_empty() { "unknown" } else if x.is_some() { "kept-not-exported" } else { "not-exported" }, text, absent.iter().map(|s| format!("{s}: {}", told.get(s).unwrap_or(&if s.contains(".inst") { "instance without name in the text" } else { "not in the text" }))).collect::<Vec<_>>().join("; "))) }
                continue;
            }
            match (x, y) {
                (Some(a), Some(Some(b))) if merge => { first[a as usize] = b; took.push((k, a, true, text.clone())); rows.push((Row::Into(a, b), text, now)) }
                (Some(a), Some(Some(b))) => { took.push((k, a, false, text.clone())); rows.push((Row::Cites(a, b), text, now)) }
                (Some(a), _) => wrappers.push((a, text, now)),
                _ => {}
            }
        }
        // the proof is what it cites and what says the same, or what that cites ..; not what another row merges
        let none = Same::default();
        let says = |i: u32| Walk::new(pack, by_name, &none).term(pack.decl(i).ty).map(|t| t.0);
        // it is still there, or another row merges it into the wrapper
        let goes_on = |first: &[u32], a: u32, c: u32| c != a && (first[c as usize] == c || first[c as usize] == a);
        for (a, text, now) in wrappers {
            let (mut p, mut way, h) = (a, vec![], says(a)?);
            while let Some(&c) = cited.value(p).iter().find(|&&c| goes_on(&first, a, c) && place[c as usize].map(|x| x.0) == place[a as usize].map(|x| x.0) && says(c).as_ref() == Ok(&h)) { way.push(c); p = c }
            if p == a { if now { bad.push(("no-proof", text, String::new())) } continue }
            // all of the chain are a now
            took.push((k, a, false, text.clone()));
            for c in way { if first[c as usize] != a { took.push((k, c, true, text.clone())); if c != p { rows.push((Row::Into(c, a), text.clone(), now)) } } first[c as usize] = a }
            rows.push((Row::Named(a, p), text, now));
        }
    }
    // two rows for one declaration, or a row for one that an earlier plan took away
    let mut by: HashMap<u32, (usize, bool, &str)> = HashMap::new();
    for (k, c, goes, text) in &took {
        if let Some(&(j, went, other)) = by.get(c) { if *k == base.len() && (j == *k || went) { bad.push(("twice", if text.contains('\t') { text.clone() } else { format!("{text}\t") }, format!("also: {}", other.replace('\t', " ")))) } }
        by.insert(*c, (*k, *goes, text));
    }
    for i in 0..n {
        let mut e = i;
        for _ in 0..50 { if first[e as usize] == e { break } e = first[e as usize] }
        if first[e as usize] != e { bad.push(("row-circle", format!("{}\t", names[i as usize]), names[e as usize].clone())) }
        first[i as usize] = e;
    }
    // what comes with a merged one (`foo.mk`, `foo._proof_1`) goes where that goes
    for i in 0..n {
        if first[i as usize] != i { continue }
        let s = &names[i as usize];
        for (dot, _) in s.rmatch_indices('.') {
            let Some(&p) = id.get(&s[..dot]) else { continue };
            if first[p as usize] != p {
                if let Some(&t) = id.get(format!("{}{}", names[first[p as usize] as usize], &s[dot..]).as_str()) { first[i as usize] = t }
                break;
            }
        }
    }
    let plain = first.clone();
    // a part of a proof is what it says, whatever its number
    let mut same = Same { first, ..Default::default() };
    let mut seen: HashMap<u64, u32> = HashMap::new();
    for i in (0..n).filter(|&i| names[i as usize].contains("._proof_") && pack.decl(i).kind == Kind::Theorem) {
        let h = Walk::new(pack, by_name, &same).term(pack.decl(i).ty)?.0;
        same.first[i as usize] = *seen.entry(h).or_insert(i);
    }
    let hash = |i: u32| -> Res<(u64, u64)> {
        let (mut w, d) = (Walk::new(pack, by_name, &same), pack.decl(i));
        Ok((w.term(d.ty)?.0, if d.kind == Kind::Def { w.term(d.values[0])?.0 } else { 0 }))
    };
    let mut conv = Conv { pack, by_name, first: &same.first, done: HashMap::new(), unfolded: vec![], why: String::new() };
    let mut unfolds = 0;
    let kind = |i: u32| pack.decl(i).kind;
    for (r, text, now) in &rows {
        if !now { continue }
        let mut no = |c: &'static str, why: String| bad.push((c, text.clone(), why));
        match *r {
            Row::Into(a, b) | Row::Named(b, a) => {
                let (x, y) = (hash(a)?, hash(b)?);
                // an axiom may go into a theorem, but a theorem does not take over an axiom instead of its proof
                if kind(a) != kind(b) && !(matches!(r, Row::Into(..)) && kind(a) == Kind::Axiom && kind(b) == Kind::Theorem) { no("kind", String::new()) }
                else if x.0 != y.0 { let ok = conv.statements(a, b); no("statement", if ok { format!("the same only with equal definitions written out: {} is not {}", conv.unfolded.first().map_or("a universe", |x| &names[x.0 as usize]), conv.unfolded.first().map_or("the other", |x| &names[x.1 as usize])) } else { conv.why.clone() }) }
                else if x.1 != y.1 { no("value", String::new()) }
            }
            Row::Cites(a, b) => {
                if kind(a) != Kind::Theorem || kind(b) != Kind::Theorem { no("kind", String::new()) }
                else if hash(a)?.0 != hash(b)?.0 { if conv.statements(a, b) { unfolds += 1 } else { no("statement", conv.why.clone()) } }
            }
        }
        // the text of the proof, moved under the name `a`, says `a` in short for something else
        if let Row::Named(a, p) = *r {
            let own = format!(".{}", public(&names[a as usize]));
            if let Some(&c) = cited.value(p).iter().chain(cited.statement(p)).find(|&&c| c != a && names[c as usize].ends_with(&own)) { no("means-itself", names[c as usize].clone()) }
        }
    }
    // what each one mentions afterwards
    let mut proof: Map<(u32, bool)> = Map::default();
    for (r, ..) in &rows { match *r { Row::Cites(a, b) => { proof.insert(a, (b, true)); } Row::Named(a, p) => { proof.insert(a, (p, false)); } Row::Into(..) => {} } }
    let below = |i: u32| -> Vec<u32> {
        let mut v = cited.statement(i).to_vec();
        match proof.get(&i) { Some(&(b, true)) => v.push(b), Some(&(p, false)) => v.extend(cited.value(p)), None => v.extend(cited.value(i)) }
        v.iter().map(|&c| plain[c as usize]).collect()
    };
    // deletion: what Lean made for `foo` goes with it; nothing kept may name something deleted, and what stands in for another one stays
    let gone: Vec<bool> = (0..n as usize).map(|i| drop[i] || drop[owner[i] as usize]).collect();
    // MADE: what the plan makes of each constant of a random case, for `judge`
    if std::env::var("MADE").is_ok() {
        let short = |i: u32| names[i as usize].rsplit('n').next().unwrap_or("");
        let mut f = std::io::BufWriter::new(std::fs::File::create(format!("{out}.made"))?);
        for i in 0..n {
            let kept = plain[i as usize] == i && !gone[i as usize];
            let mut v: Vec<usize> = if kept { below(i).iter().map(|&c| short(c).parse()).collect::<Result<_, _>>()? } else { vec![] };
            v.sort_unstable();
            v.dedup();
            let case = names[i as usize].trim_start_matches("Results.C").split('n').next().unwrap_or("");
            writeln!(f, "{case}\t{}:{}:{}:{}", short(i), short(plain[i as usize]), u8::from(gone[i as usize]), v.iter().map(usize::to_string).collect::<Vec<_>>().join(","))?;
        }
    }
    for i in (0..n).filter(|&i| plain[i as usize] == i && !gone[i as usize]) {
        for c in below(i) { if gone[c as usize] { bad.push(("needs-deleted", format!("{}\t", names[i as usize]), names[c as usize].clone())) } }
    }
    for (r, text, _) in &rows {
        let (Row::Into(_, b) | Row::Cites(_, b) | Row::Named(b, _)) = *r;
        let b = plain[b as usize];
        if plain[b as usize] != b || gone[b as usize] { bad.push(("stand-in-gone", text.clone(), names[b as usize].clone())) }
    }
    // FROZEN: comparator.json. The main theorems and what they reach: statements, values of what is no theorem, whole inductive types
    if let Ok(file) = std::env::var("FROZEN") {
        let json: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(file)?)?;
        let roots: Vec<&str> = json["theorem_names"].as_array().ok_or("theorem_names")?.iter().filter_map(|x| x.as_str()).filter(|s| s.starts_with("Results.")).collect();
        let (mut cone, mut todo) = (vec![false; n as usize], vec![]);
        for r in &roots { match id.get(r) { Some(&i) => todo.push(i), None => bad.push(("frozen-not-found", format!("{r}\t"), String::new())) } }
        while let Some(i) = todo.pop() {
            if std::mem::replace(&mut cone[i as usize], true) { continue }
            todo.extend(cited.statement(i));
            if kind(i) != Kind::Theorem { todo.extend(cited.value(i)) }
            let g = pack.decl(i).group;
            todo.extend((g..n).take_while(|&j| pack.decl(j).group == g));
        }
        for i in (0..n).filter(|&i| cone[i as usize] && (plain[i as usize] != i || gone[i as usize])) {
            bad.push((if kind(i) == Kind::Theorem { "frozen-proof" } else { "frozen" }, format!("{}\t", names[i as usize]), names[plain[i as usize] as usize].clone()))
        }
        println!("frozen: {} main theorems reach {} of {n} constants", roots.len(), cone.iter().filter(|&&c| c).count());
    }
    // places: a with the proof of p stands where p stood
    let old = place.clone();
    for (r, ..) in &rows { if let Row::Named(a, p) = *r { place[a as usize] = old[p as usize] } }
    for i in 0..n as usize { place[i] = place[owner[i] as usize] }
    let (mut edges, mut late) = (HashSet::new(), HashSet::new());
    for i in (0..n).filter(|&i| plain[i as usize] == i && !gone[i as usize]) {
        let Some(at) = place[i as usize] else { continue };
        let before: HashSet<u32> = cited.statement(i).iter().chain(cited.value(i)).copied().collect();
        for c in below(i) {
            let Some(to) = place[c as usize] else { continue };
            if to.0 != at.0 { if !before.contains(&c) { edges.insert((at.0, to.0)); } }
            else if to.1 > at.1 && owner[c as usize] != owner[i as usize] && (old[c as usize] <= old[i as usize] || !before.contains(&c)) { late.insert((owner[i as usize], owner[c as usize])); }
        }
    }
    // circles: 0 new, 1 open, 2 done
    let (mut state, mut circles) = (vec![0u8; n as usize], vec![]);
    for root in 0..n {
        if state[root as usize] != 0 || plain[root as usize] != root || gone[root as usize] { continue }
        state[root as usize] = 1;
        let mut stack = vec![(root, below(root), 0)];
        while let Some((i, kids, at)) = stack.last_mut() {
            let Some(&c) = kids.get(*at) else { state[*i as usize] = 2; stack.pop(); continue };
            *at += 1;
            // an inductive type and what comes with it name each other
            if gone[c as usize] || pack.decl(c).group == pack.decl(*i).group && c != *i { continue }
            match state[c as usize] {
                0 => { state[c as usize] = 1; stack.push((c, below(c), 0)) }
                1 => { let from = stack.iter().position(|s| s.0 == c).unwrap_or(0); circles.push(stack[from..].iter().map(|s| names[s.0 as usize].as_str()).collect::<Vec<_>>().join(" > ")) }
                _ => {}
            }
        }
    }
    let imports = std::env::var("IMPORTS").map(std::fs::read_to_string);
    // IMPORTS: lines `file TAB file it imports`. A new need must not lead back
    if let Ok(text) = &imports {
        let text = text.as_ref().map_err(|e| e.to_string())?;
        let mut graph: HashMap<u32, Vec<u32>> = HashMap::new();
        for (a, b) in text.lines().filter_map(|l| l.split_once('\t')) { 
            // also a file that only imports others and declares nothing
            let mut number = |f| { let k = files.len() as u32; *files.entry(f).or_insert(k) };
            let (a, b) = (number(a), number(b));
            graph.entry(a).or_default().push(b);
        }
        for &(a, b) in &edges { graph.entry(a).or_default().push(b) }
        for &(a, b) in &edges {
            let (mut seen, mut todo) = (HashSet::new(), vec![b]);
            while let Some(f) = todo.pop() { if f != a && seen.insert(f) { todo.extend(graph.get(&f).into_iter().flatten()) } else if f == a { let p = |x: u32| *files.iter().find(|e| *e.1 == x).unwrap().0; bad.push(("file-circle", format!("\t{}", p(a)), p(b).into())); break } }
        }
    }
    for c in circles { bad.push(("circle", format!("{c}\t"), String::new())) }
    for (i, c) in late { bad.push(("stands-later", format!("{}\t", names[i as usize]), names[c as usize].clone())) }
    let mut f = std::io::BufWriter::new(std::fs::File::create(out)?);
    for (c, t, why) in &bad { writeln!(f, "{c}\t{t}\t{why}")? }
    let mut path = vec![""; files.len()];
    files.iter().for_each(|(s, &i)| path[i as usize] = s);
    let mut f = std::io::BufWriter::new(std::fs::File::create(format!("{out}.edges"))?);
    for (a, b) in &edges { writeln!(f, "{}\t{}", path[*a as usize], path[*b as usize])? }
    let mut count: Vec<(&str, usize)> = vec![];
    for b in &bad { match count.iter_mut().find(|c| c.0 == b.0) { Some(c) => c.1 += 1, None => count.push((b.0, 1)) } }
    println!("{last}: {asked} rows, {drops} of them deletions; citations that unfold equal definitions {unfolds}; {}", count.iter().map(|(c, n)| format!("{c} {n}")).collect::<Vec<_>>().join(", "));
    Ok(())
}
