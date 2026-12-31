//! What a compiled file tells the files above it, as facts: (table, key, sum). A question a file asked is a key; its answer is the row of all sums under that key, in the order of loading.
use crate::olean::*; use std::collections::{HashMap, HashSet};
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum When { Asked(u64), Own(u64, Option<u64>), Always, Text(Vec<String>), Grind }   // which files a fact can touch: those that asked this name; those that asked this table (its own key; in notes without such keys the name, or none: all); all; those whose text has one of these words; those that run `grind`
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Fact { pub table: String, pub key: u64, pub val: u64, pub when: When, pub set: bool, pub shown: String }
pub struct Module { pub imports: Vec<String>, pub facts: Vec<Fact>, pub sum: u64 }
pub fn name_key(h: u64) -> u64 { let k = mix(h << 1); k + (k == 0) as u64 }
pub fn space_key(h: u64) -> u64 { let k = mix(h << 1 | 1); k + (k == 0) as u64 }
pub fn pair(a: u64, b: u64) -> u64 { mix(mix(a) ^ b) }   // as in asked.c: a key of a table of its own
fn full(k: u64) -> u64 { k + (k == 0) as u64 }
const ELIM: u64 = 8;   // as in asked.c
/// tables that no compile of another file reads for its result: positions, linters, `shake`, suggestions
const OUT: [&str; 9] = ["sineQueNon", "symbolFrequency", "declRangeExt", "lintLogExt", "extraModUses", "indirectModUseExt", "completionBlackListExt", "deprecatedModuleExt", "modPkgExt"];
/// tables read by the name of a declaration (first part of the entry, or the entry)
const BY_NAME: [&str; 47] = ["exportedAxiomsExt", "reducibilityCore", "reducibilityExtra", "noncomputableExt", "backwardDefeqAttr", "defeqAttr", "inlineAttrs", "baseExt", "monoExt", "impureSigExt", "declMapExt", "functionSummariesExt", "extension", "monoTypeExt", "protectedExt",
  "congrKindsExt", "specExtension", "projectionFnInfoExt", "structureExt", "trivialStructureInfoExt", "impureTrivialStructureInfoExt", "impureTypeExt", "ctorLayoutExt", "auxRecExt", "noConfusionExt", "recExt", "metaExt", "eqnInfoExt", "aliasExtension", "classExtension", "simpsAttr",
  "eqnsAttribute", "privateConstKindsExt", "aliasExt", "inheritDocStringExt", "elabAsElim", "sparseCasesOnExt", "docStringExt", "defaultInstanceExtension", "externAttr", "implementedByAttr", "deprecatedAttr", "matchPatternAttr", "elabWithoutExpectedTypeAttr", "irreducibleExt", "macroAttribute", "appUnexpanderAttribute"];
/// tables that are trees of patterns, read by the head of the term; which part of the entry has the pattern
const BY_HEAD: [(&str, usize); 7] = [("simpExtension", 0), ("instanceExtension", 0), ("extExtension", 2), ("normCastExt.up", 0), ("normCastExt.down", 0), ("normCastExt.squash", 0), ("pushCastExt", 0)];
fn is(t: &str, x: &str) -> bool { t == x || t.ends_with(x) && t.as_bytes()[t.len() - x.len() - 1] == b'.' }
/// `m`: the module; in which file a name stands is part of the answer (Lean asks for it, and the .ilean has it). Proofs of theorems count (the kernel may unfold them), unless LOOSE is set.
pub fn read(p: &str, m: &str) -> Result<Module, String> {
    let place = m.bytes().fold(17, |h, b| mix(h ^ b as u64)); let loose = std::env::var_os("LOOSE").is_some();
    let mut o = Olean::read(p)?; let mut f: Vec<Fact> = vec![]; let mut consts: HashMap<u64, (u64, u64)> = HashMap::new(); let mut code = 0u64; let r = o.root();
    let imports = o.items(o.field(r, 0)).into_iter().map(|i| o.name(o.field(i, 0))).collect();
    let mut add = |table: &str, key: u64, val: u64, when: When, set: bool, shown: String| { let when = if shown.contains("_@") { match when { When::Own(k, _) => When::Own(k, None), _ => When::Always } } else { when };   // the recorder leaves such names out, so they count for all; the keys of a table of its own have no names, so there it keeps them
        f.push(Fact { table: table.into(), key, val, when, set, shown }) };
    for r in o.roots() { let left = if loose { inside(&o, r) } else { HashSet::new() };
    for (n, c) in o.items(o.field(r, 1)).into_iter().zip(o.items(o.field(r, 2))) {
        let h = o.name_hash(n).unwrap_or(0); if left.contains(&h) { continue } let v = o.field(c, 0);
        let s = if loose && o.tag(c) == 2 { let (a, b) = (o.field(v, 0), o.field(v, 2)); mix(o.hash(a)).wrapping_add(o.hash(b)) ^ 2 } else { let s = o.hash(c); code = mix(code ^ s); s };   // LOOSE: of a theorem not the proof
        consts.insert(h, (s, v)); let k = name_key(h); add("constant", k, s.wrapping_add(place), When::Asked(k), false, o.name(n));
    }
    for n in o.items(o.field(r, 3)) { if let Some(h) = o.name_hash(n) { if left.contains(&h) { continue } let k = name_key(h); add("code", k, 1, When::Asked(k), true, o.name(n)) } }
    for e in o.items(o.field(r, 4)) {
        let th = o.name_hash(o.field(e, 0)).unwrap_or(0); let t = o.name(o.field(e, 0)); let v = o.items(o.field(e, 1)); if v.is_empty() || OUT.iter().any(|x| is(&t, x)) { continue }
        for x in v {
            let val = o.hash(x);
            if is(&t, "namespacesExt") { if let Some(h) = o.name_hash(x) { let k = space_key(h); add(&t, k, 1, When::Asked(k), true, o.name(x)) } continue }
            // `global a` or `scoped N a`; the namespace is left out of account: then the fact touches more files, never fewer
            let a = if !Olean::boxed(x) && !o.is_name(x) && o.tag(x) == 0 && o.fields(x) == 1 { o.field(x, 0) } else if !Olean::boxed(x) && o.tag(x) == 1 && o.fields(x) == 2 && !o.is_name(x) && o.is_name(o.field(x, 0)) { o.field(x, 1) } else { x };
            if let Some((_, i)) = BY_HEAD.iter().find(|(n, _)| is(&t, n)) {
                let mut own = None; let mut head = None;
                let th = if *i == 0 && !is(&t, "instanceExtension") { match o.tag(a) { 0 => o.field(a, 0), _ => { own = Some(o.field(a, 0)); 0 } } } else { a };
                if th != 0 { let ks = o.field(th, *i); if o.is_array(ks) && o.len(ks) > 0 { let k = o.get(ks, 0); if !Olean::boxed(k) && o.tag(k) == 4 { head = Some(o.field(k, 0)) } } } else { head = own }
                match head.and_then(|n| o.name_hash(n).map(|h| (h, o.name(n)))) { Some((h, n)) => { let k = name_key(h); add(&t, k, val, When::Asked(k), false, n) } None => add(&t, 1, val, When::Always, false, "any term".into()) }
                continue
            }
            if is(&t, "parserExtension") {
                let of = |o: &Olean, k: u64| -> Vec<String> { let mut w = vec![]; let mut seen = std::collections::HashSet::new(); let mut st = vec![k]; while let Some(p) = st.pop() { if Olean::boxed(p) || o.is_name(p) || !seen.insert(p) { continue } if o.is_string(p) { continue }
                    // `ParserDescr.symbol "w"` and its kin: an application of that constant to a text
                    if o.fields(p) == 2 && o.tag(p) == 5 { let (g, l) = (o.field(p, 0), o.field(p, 1)); if !Olean::boxed(g) && !Olean::boxed(l) && o.tag(g) == 4 && o.tag(l) == 9 && o.name(o.field(g, 0)).starts_with("Lean.ParserDescr.") { let t = o.field(l, 0); if o.fields(t) == 1 && o.is_string(o.field(t, 0)) { let s = o.string(o.field(t, 0)).trim().to_string(); if !s.is_empty() { w.push(s) } } } }
                    { for i in 0..o.fields(p) { st.push(o.field(p, i)) } } } w.sort(); w.dedup(); w };
                match o.tag(a) {
                    0 => { let s = o.string(o.field(a, 0)).trim().to_string(); add(&t, mix(val), 1, When::Text(vec![s.clone()]), true, format!("token {s}")) }
                    1 => if let Some(h) = o.name_hash(o.field(a, 0)) { let k = name_key(h); add(&t, k, 1, When::Asked(k), true, o.name(o.field(a, 0))) },
                    3 => { let d = o.field(a, 1); let c = consts.get(&o.name_hash(d).unwrap_or(0)).copied(); let w = c.map(|(_, v)| of(&o, o.field(v, 1))).unwrap_or_default(); let n = o.name(d);
                           add(&t, 2, mix(val) ^ c.map_or(0, |c| c.0), if w.is_empty() { When::Always } else { When::Text(w) }, false, format!("syntax {n}")) }
                    _ => add(&t, 2, val, When::Always, false, "a category".into()),
                }
                continue
            }
            if is(&t, "customEliminatorExt") && !Olean::boxed(a) && o.fields(a) == 2 && o.is_array(o.field(a, 0)) {   // a map (induction, types) -> eliminator
                let ns = o.items(o.field(a, 0)); let k = full(ns.iter().fold(pair(ELIM, o.byte(a, 0) as u64), |k, n| pair(k, o.name_hash(*n).unwrap_or(1723)))); let s: Vec<String> = ns.iter().map(|n| o.name(*n)).collect();
                add(&t, k, val, When::Own(k, None), false, s.join(" ")); continue
            }
            if is(&t, "grindExt") { add(&t, 3, val, When::Grind, false, "grind".into()); continue }
            if BY_NAME.iter().any(|n| is(&t, n)) {
                let n = keyed(&o, a);
                if let Some(h) = o.name_hash(n) { if left.contains(&h) { continue } let k = name_key(h); let m = if t.ends_with("Attribute") && o.fields(a) == 2 { consts.get(&o.name_hash(o.field(a, 1)).unwrap_or(0)).map_or(code, |c| c.0) } else { 0 }; let w = if is(&t, "monoExt") || is(&t, "baseExt") { When::Own(full(pair(th, h)), Some(k)) } else { When::Asked(k) }; add(&t, k, val ^ m, w, false, o.name(n)); continue }
            }
            // everything else: every file above reads it. If it names code that runs in the compiler, all definitions of the file count.
            let m = if ["Attribute", "simproc", "Simproc"].iter().any(|w| t.contains(w)) { code } else { 0 }; add(&t, 4, val ^ m, When::Always, false, "whole table".into());
        }
    } }
    let mut sum = 7; for x in &f { sum = mix(sum ^ mix(x.key ^ x.val.rotate_left(9))) } Ok(Module { imports, facts: f, sum })
}
/// the name by which an entry of a table of BY_NAME is found
fn keyed(o: &Olean, a: u64) -> u64 { if o.is_name(a) { a } else if o.fields(a) > 0 { let b = o.field(a, 0); if !Olean::boxed(b) && !o.is_name(b) && o.fields(b) > 0 && o.is_name(o.field(b, 0)) { o.field(b, 0) } else { b } } else { a } }
/// names Lean reserves: whoever asks for `f.eq_1` or `f.congr_simp` first makes it, from `f` alone, and always the same (`realizeConst`); no text can declare them
fn reserved(s: &str) -> bool { let Some((_, w)) = s.rsplit_once('.') else { return false }; ["eq_def", "eq_unfold", "congr_simp", "induct", "induct_unfolding", "fun_cases", "fun_cases_unfolding", "mutual_induct"].contains(&w) || ["eq_", "hcongr_", "congr_eq_"].iter().any(|p| w.strip_prefix(p).is_some_and(|x| !x.is_empty() && x.bytes().all(|b| b.is_ascii_digit()))) }
/// The constants Lean made inside proofs of theorems, which nothing the file shows leads to (Heads.lean, `inside_unseen`), and theorems with a reserved name to which nothing leads (`asked_or_not`). `x` is one of the first if both hold:
/// it stands below a theorem of the file (or below such a constant) by a part of a name that Lean makes (`_proof_1`, `match_1`); no type, no value of a definition and no table of the file leads to it, however indirectly; entries found by its own name go with it.
fn inside(o: &Olean, r: u64) -> HashSet<u64> {
    let own = |n: u64| { let s = o.name(n); match s.strip_prefix("_private.").and_then(|t| t.find(".0.").map(|i| t[i + 3..].to_string())) { Some(t) => t, None => s } };
    let made = |w: &str| w.starts_with('_') || w.bytes().all(|b| b.is_ascii_digit()) || ["match_", "proof_", "eq_"].iter().any(|p| w.strip_prefix(p).is_some_and(|x| !x.is_empty() && x.bytes().all(|b| b.is_ascii_digit() || b == b'_')));
    let cs: Vec<(u64, String, u64)> = o.items(o.field(r, 1)).into_iter().zip(o.items(o.field(r, 2))).filter_map(|(n, c)| o.name_hash(n).map(|h| (h, own(n), c))).collect();
    let theorem: HashMap<&str, bool> = cs.iter().map(|(_, s, c)| (s.as_str(), o.tag(*c) == 2)).collect();
    // below a theorem: the nearest constant above it in the name is a theorem, or is itself made there
    fn below(s: &str, t: &HashMap<&str, bool>, made: &dyn Fn(&str) -> bool) -> bool { let mut p = s; let mut m = false; while let Some(i) = p.rfind('.') { m |= made(&p[i + 1..]); p = &p[..i]; if let Some(&th) = t.get(p) { return m && (th || below(p, t, made)) } } false }
    let mut may: HashMap<u64, u64> = cs.iter().filter(|(_, s, c)| o.tag(*c) == 2 && reserved(s) || below(s, &theorem, &made)).map(|(h, _, c)| (*h, *c)).collect(); if may.is_empty() { return HashSet::new() }
    let shown = |c: u64| -> Vec<u64> { let v = o.field(c, 0); if o.tag(c) == 2 { let mut w = vec![o.field(v, 0)]; w.extend((2..o.fields(v)).map(|i| o.field(v, i))); w } else { vec![c] } };   // of a theorem all but the proof
    let mut todo: Vec<u64> = cs.iter().filter(|(h, _, _)| !may.contains_key(h)).flat_map(|(_, _, c)| shown(*c)).collect(); let mut rows: HashMap<u64, Vec<u64>> = HashMap::new();
    for e in o.items(o.field(r, 4)) { let t = o.name(o.field(e, 0)); if OUT.iter().any(|x| is(&t, x)) || is(&t, "exportedAxiomsExt") { continue }
        for x in o.items(o.field(e, 1)) { let a = if !Olean::boxed(x) && !o.is_name(x) && o.tag(x) == 0 && o.fields(x) == 1 { o.field(x, 0) } else { x };
            match o.name_hash(keyed(o, a)) { Some(h) if may.contains_key(&h) && BY_NAME.iter().any(|n| is(&t, n)) => rows.entry(h).or_default().push(x), _ => todo.push(x) } } }
    let mut seen = HashSet::new();
    while let Some(p) = todo.pop() { if Olean::boxed(p) || !seen.insert(p) { continue }
        if let Some(h) = o.name_hash(p) { if let Some(c) = may.remove(&h) { todo.extend(shown(c)); todo.extend(rows.remove(&h).unwrap_or_default()) } continue }
        if o.is_array(p) { todo.extend(o.items(p)) } else { for i in 0..o.fields(p) { todo.push(o.field(p, i)) } if matches!(o.tag(p), 247 | 244 | 251..=254) { todo.push(o.behind(p)) } } }
    may.into_keys().collect()
}
/// every part of a compiled file with its full sum (proofs too): the names of the parts that differ
pub fn differ(p: &str, q: &str) -> Result<Vec<String>, String> {
    let mut v: Vec<std::collections::BTreeMap<String, u64>> = vec![];
    for x in [p, q] { let mut o = Olean::read(x)?; let mut m = std::collections::BTreeMap::new();
        for (j, r) in o.roots().into_iter().enumerate() { let of = if j == 0 { "" } else { "private " };
        for (i, n) in ["imports", "names", "constants", "code names"].iter().enumerate() { let f = o.field(r, i); m.insert(format!("{of}{n}"), o.hash(f)); }
        for e in o.items(o.field(r, 4)) { let f = o.field(e, 1); if o.len(f) > 0 { m.insert(format!("{of}{}", o.name(o.field(e, 0))), o.hash(f)); } } } v.push(m) }
    Ok(v[0].keys().chain(v[1].keys()).collect::<std::collections::BTreeSet<_>>().into_iter().filter(|k| v[0].get(*k) != v[1].get(*k)).map(|k| if OUT.iter().any(|x| is(k, x)) { format!("({k})") } else { k.clone() }).collect())
}
