//! `weaken`: asks for a weaker class in the statements of theorems where one will do (`[Field K]` -> `[CommRing K]`). `Weaker.lean` finds and
//! proves them; here the place in the text is found. Callers need no change: Lean finds the weaker instance from the stronger one.
//! A binder of a `variable` line changes there, and only if everything that takes it from there agrees.
use crate::{
    assume::{rows, squeeze, stays},
    blocks::Blocks,
    direct::Held,
    text::*,
    tree::{Direct, Tree, tail},
    variables::*,
};
use auto_general::{Res, edit::Edit};
use serde::Deserialize;
use std::{
    collections::{BTreeMap, BTreeSet, HashMap},
    fs,
};

const WEAKER: &str = include_str!("../../Weaker.lean");

/// A row of `Weaker.lean`, which says what the letters mean.
#[derive(Deserialize)]
struct Find {
    n: String,
    j: usize,
    p: String,
    t: String,
    needs: Vec<String>,
}

fn finds(tree: &Tree, d: &Direct, keep: &[&str]) -> Res<Vec<Find>> {
    let at = |f: &str| format!("{}/{f}", tree.state);
    auto_general::store::rough(at("Weaker.lean"), "import Lean\n".to_string() + &tree.modules().keys().map(|m| format!("import {m}\n")).collect::<String>() + WEAKER)?;
    auto_general::store::rough(at("weaker.keep"), keep.join("\n"))?;
    let (ok, text) = tree.sandboxed(d, &at("Weaker.lean"), &[("FACTS_IN", at("facts.in")), ("FACTS_KEEP", at("weaker.keep")), ("WEAKER_OUT", at("weaker.out"))])?;
    if !ok {
        return Err(format!("looking for weaker classes failed: {}", tail(&text)).into());
    }
    fs::read_to_string(at("weaker.out"))?.lines().map(|l| Ok(serde_json::from_str(l)?)).collect()
}

pub fn weaken(tree: &Tree, blocks: &Blocks, d: &Direct, inside: &BTreeSet<String>) -> Res<(Vec<Edit>, Vec<Held>)> {
    let rows = rows(tree, d)?;
    let owner: HashMap<&str, usize> = blocks.all.iter().enumerate().flat_map(|(i, b)| b.names.iter().map(move |n| (n.as_str(), i))).collect();
    let mut held = vec![];
    let keep: Vec<&str> = rows.iter().filter(|r| owner.get(r.n.as_str()).is_some_and(|&i| stays(&blocks.all[i], d, inside).is_some())).map(|r| r.n.as_str()).collect();
    let finds = finds(tree, d, &keep)?;
    let good: BTreeMap<(&str, usize), &Find> = finds.iter().filter(|f| !f.p.is_empty()).map(|f| ((f.n.as_str(), f.j), f)).collect();
    let mut code = BTreeMap::<String, String>::new();
    for b in blocks.all.iter().filter(|b| !b.file.is_empty()) {
        if !code.contains_key(&b.file) {
            code.insert(b.file.clone(), blank(&tree.read(&b.file)?));
        }
    }
    // the place of a class in the text -> who takes it from there
    let shared = Shared::read(&rows, blocks, &owner, &code);
    let mut takers = BTreeMap::<(&str, usize, usize), Vec<(&str, usize)>>::new();
    for r in rows.iter().filter(|r| !public(&r.n).contains("._")) {
        let Some(b) = owner.get(r.n.as_str()).map(|&i| &blocks.all[i]) else { continue };
        for (j, a) in r.a.iter().enumerate().filter(|a| a.1.b == "[") {
            let place = match shared.origin.get(&(r.n.as_str(), j)) {
                Some(Origin::Own(p)) => p,
                Some(Origin::Variable(k)) => &shared.lines[b.file.as_str()][*k].0.binder.of,
                None if good.contains_key(&(r.n.as_str(), j)) => {
                    held.push(Held { file: b.file.clone(), start: b.start, name: format!("{} [{}]", public(&r.n), a.t), why: "the place of the class in the text was not found".into() });
                    continue;
                }
                None => continue,
            };
            takers.entry((&b.file, place.start, place.end)).or_default().push((&r.n, j));
        }
    }
    let mut edits = vec![];
    for ((file, start, end), who) in &takers {
        let some: Vec<&Find> = who.iter().filter_map(|w| good.get(w).copied()).collect();
        let Some(f) = some.first() else { continue };
        let old = code[*file][*start..*end].trim();
        if some.len() < who.len() || some.iter().any(|x| x.p != f.p) {
            for x in &some {
                held.push(Held { file: file.to_string(), start: blocks.all[owner[x.n.as_str()]].start, name: format!("{} [{old}]", public(&x.n)), why: format!("others that share its `variable` line need the class (or another one than `{}`)", f.p) });
            }
            continue;
        }
        let rest = old.split_once(char::is_whitespace).map_or("", |x| x.1);
        let new = format!("{} {rest}", f.p);
        let new = if squeeze(&new) == squeeze(&f.t) { new } else { f.t.clone() };
        let put = code[*file][*start..*end].replace(old, &new);
        let names: Vec<String> = some.iter().map(|x| public(&x.n).to_string()).collect();
        edits.push(Edit { file: file.to_string(), start: *start, end: *end, put, id: format!("{} [{old}]", names[0]), mark: format!("[{old}] -> [{new}]"), names, ..Default::default() });
    }
    // what rests on a theorem that keeps its class keeps its own
    let rests: HashMap<&str, BTreeSet<&str>> = finds.iter().map(|f| (public(&f.n), f.needs.iter().map(|n| public(n)).collect())).collect();
    let weaker: BTreeSet<&str> = good.keys().map(|k| public(k.0)).collect();
    loop {
        let on: BTreeSet<String> = edits.iter().flat_map(|e: &Edit| e.names.clone()).collect();
        let lost = |e: &Edit| e.names.iter().any(|n| rests[n.as_str()].iter().any(|m| weaker.contains(m) && !on.contains(*m)));
        let (out, stay): (Vec<Edit>, Vec<Edit>) = edits.into_iter().partition(lost);
        edits = stay;
        if out.is_empty() {
            break;
        }
        held.extend(out.into_iter().map(|e| Held { file: e.file, start: e.start, name: e.id, why: "it uses a theorem that keeps its class".into() }));
    }
    let users: Vec<Vec<String>> = edits.iter().map(|e| edits.iter().filter(|u| u.label() != e.label() && u.names.iter().any(|n| rests[n.as_str()].iter().any(|m| e.names.iter().any(|x| x == m)))).map(Edit::label).collect()).collect();
    edits.iter_mut().zip(users).for_each(|(e, u)| e.needs = u);
    Ok((edits, held))
}
