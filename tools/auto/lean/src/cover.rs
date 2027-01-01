//! Kind `cover`: a theorem that is a special case of another one (Cover.lean finds and proves them). It goes, and its callers cite the general one;
//! or, where it has to stay or its callers would gain nothing, its proof becomes one line. The changes at the callers are those of `dedup` (merge.rs).
use crate::{
    blocks::{Blocks, Keep},
    direct::Held,
    merge::*,
    text::*,
    tree::{Direct, Tree, tail},
};
use auto_general::{Res, edit::{Edit, Place}, rounds::Message};
use serde::Deserialize;
use std::{collections::{BTreeMap, BTreeSet, HashMap}, fs};

const COVER: &str = include_str!("../../Cover.lean");

/// A row of `Cover.lean`, which says what the letters mean.
#[derive(Deserialize)]
struct Row { n: String, g: String, t: String, c: bool }

/// The pairs of `order.tsv` (lines, only sides of `max`, then `file:line:constant` for each theorem of a group) as the compiled files name them, each way round.
fn pairs(tree: &Tree, d: &Direct, path: &str) -> Res<String> {
    let (facts, modules) = (tree.facts()?, tree.modules());
    // a private name begins with the path of the file as it was compiled, so file and public name are the key
    let own: HashMap<(&str, &str), &str> = facts.iter().flat_map(|(m, fs)| fs.iter().map(|f| ((modules[m].as_str(), public(&f.n)), f.n.as_str()))).collect();
    let (mut out, mut gone) = (String::new(), 0);
    for l in fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?.lines() {
        let mut group = vec![];
        for (file, name) in l.split('\t').skip(2).map(|m| m.split_once(':').and_then(|(f, r)| Some((f, r.split_once(':')?.1))).ok_or(format!("{path}: {l}"))).collect::<Result<Vec<_>, _>>()? {
            match own.get(&(file, public(name))) {
                Some(n) => group.push((*n, d.here(file))),
                None => gone += (d.here(file) && fs::exists(tree.full(file))?) as usize,
            }
        }
        for (n, _) in group.iter().filter(|x| x.1) {
            // a private one in a file that is not to be edited cannot be cited
            group.iter().filter(|g| g.0 != *n && (g.1 || !g.0.starts_with("_private."))).for_each(|g| out += &format!("{n}\t{}\n", g.0));
        }
    }
    println!("{gone} names of the table are gone from the text; {} pairs to try", out.lines().count());
    Ok(out)
}

fn rows(tree: &Tree, d: &Direct, order: Option<&str>) -> Res<Vec<Row>> {
    let (at, modules) = (|f: &str| format!("{}/{f}", tree.state), tree.modules());
    auto_general::store::rough(at("Cover.lean"), "import Lean\n".to_string() + &modules.keys().map(|m| format!("import {m}\n")).collect::<String>() + COVER)?;
    auto_general::store::rough(at("cover.in"), modules.keys().map(|m| format!("{m}\n")).collect::<String>())?;
    let mut env = vec![("FACTS_IN", at("cover.in")), ("COVER_OUT", at("cover.out"))];
    if let Some(path) = order {
        auto_general::store::rough(at("cover.pairs"), pairs(tree, d, path)?)?;
        env.push(("COVER_PAIRS", at("cover.pairs")));
    }
    let (ok, text) = tree.sandboxed(d, &at("Cover.lean"), &env)?;
    if !ok {
        return Err(format!("looking for special cases failed: {}", tail(&text)).into());
    }
    fs::read_to_string(at("cover.out"))?.lines().map(|l| Ok(serde_json::from_str(l)?)).collect()
}

fn dense(text: &str) -> usize {
    text.split_whitespace().map(|w| w.chars().count() + 1).sum()
}

impl Find<'_> {
    /// The special one goes, if that makes the whole shorter.
    fn go(&mut self, i: usize, kept: usize, r: &Row) -> Why<(Vec<Place>, Merge)> {
        if self.all[i].attributes.split(", ").any(|x| !x.is_empty() && !self.has(kept, x)) {
            return Err("it has an attribute that the general one does not have".into());
        }
        if self.more.contains_key(&i) {
            return Err("its attributes make further names, with their own arguments".into());
        }
        if !r.c {
            return Err("the general one fits only where the statement is known".into());
        }
        let explicit = self.fact[self.name[&i]].b.iter().enumerate().filter(|b| !b.1.ends_with(['{', '⦃', '['])).map(|b| b.0).collect();
        self.peers = BTreeSet::from([i]);
        let (also, merge) = self.try_merge(i, kept, Some(&Call { term: r.t.clone(), explicit }))?;
        let more: isize = also.iter().map(|p| dense(&p.put) as isize - dense(&self.texts[p.file.as_str()].0[p.start..p.end]) as isize).sum::<isize>() + merge.short.iter().map(|s| dense(&s.line) as isize).sum::<isize>();
        let to = self.module(kept);
        let mut lines: BTreeSet<(&str, usize, &str)> = merge.short.iter().map(|s| (s.file.as_str(), s.at, s.line.as_str())).collect();
        lines.extend(merge.users.iter().filter(|u| self.all.iter().find(|b| b.file == u.0).is_some_and(|b| !self.sees_first.has(self.sees.index[&b.module], to))).map(|u| (u.0.as_str(), 0, "import")));
        if more >= dense(self.code(i)) as isize || lines.len() >= code_lines(self.code(i)) {
            return Err("its callers would grow by more than it takes".into());
        }
        Ok((also, merge))
    }

    /// It stays, and its proof is a citation: the place, and how many lines go.
    fn line(&mut self, i: usize, kept: usize, r: &Row) -> Why<(Place, Vec<Place>, usize)> {
        self.peers.clear();
        let (a, at, to) = (&self.all[i], self.module(i), self.module(kept));
        if matches!(a.keep, Some(Keep::Frozen | Keep::Protected)) {
            return Err("frozen".into());
        }
        if if at == to { self.start(kept) >= a.start } else { self.sees.has(to, at) } {
            return Err("the general one stands below it".into());
        }
        let mut also = vec![];
        if self.name[&kept].starts_with("_private.") && at != to {
            also.push(self.opened(kept).ok_or("the other one is private in another file")?);
        }
        if self.clash(at, to).is_some() {
            return Err("a new import would bring a name that is there already".into());
        }
        let (code, file) = (self.code(i), &self.texts[a.file.as_str()].1);
        let from = proof_start(code).ok_or("its proof has no `:=`")?;
        let (own, _) = binders(&code[..from]);
        let above: BTreeSet<&str> = file[..a.start].lines().filter(|l| l.starts_with("variable")).flat_map(tokens).collect();
        let names: Vec<&str> = self.fact[self.name[&i]].b.iter().map(|b| b.trim_end_matches(['{', '⦃', '['])).collect();
        let mut term = r.t.clone();
        for (k, n) in names.iter().enumerate().rev() {
            let hole = format!("cover{k}x");
            if term.contains(&hole) {
                if (own.contains(n) || above.contains(n)) && *n != "_" && names.iter().filter(|m| *m == n).count() == 1 {
                    term = term.replace(&hole, n);
                } else if term.starts_with("coverGx") && term.matches(&hole).count() == 1 && term.ends_with(&format!(" {hole}")) {
                    term.truncate(term.len() - hole.len() - 1); // it stands behind the colon
                } else {
                    return Err("an argument that the citation needs has no name".into());
                }
            }
        }
        let term = term.replace("coverGx", &format!("_root_.{}", public(self.name[&kept])));
        let column = code[..from].rsplit('\n').next().unwrap_or("").chars().count() + (code[..from].lines().count() < 2) as usize * (a.start - file[..a.start].rfind('\n').map_or(0, |n| n + 1));
        let put = format!(":={}{term}", if column + term.chars().count() + 3 <= 100 { " " } else { "\n  " });
        let (was, now) = (code_lines(&code[from..]), code_lines(&put) + !self.sees_first.has(at, to) as usize);
        if was <= now {
            return Err("it saves nothing: its proof is as short as a citation".into());
        }
        let place = Place { file: a.file.clone(), start: a.start + from, end: a.end, put };
        self.sees.add(at, to);
        self.freed.extend((!also.is_empty()).then_some(kept));
        Ok((place, also, was - now))
    }
}

/// `order`: only the pairs of this table, theorems that are equal but for the order of their inputs.
pub fn cover(tree: &Tree, blocks: &Blocks, d: &Direct, inside: &BTreeSet<String>, order: Option<&str>) -> Res<Found> {
    let (all, facts, rows, same) = (&blocks.all, tree.facts()?, rows(tree, d, order)?, HashMap::new());
    let mut find = Find::read(tree, blocks, &facts, &same)?;
    let owner: HashMap<&str, usize> = find.name.iter().map(|(i, n)| (*n, *i)).collect();
    let mut general = BTreeMap::<usize, Vec<(usize, &Row)>>::new();
    for r in rows.iter().filter(|r| !r.t.is_empty()) {
        if let (Some(&i), Some(&g)) = (owner.get(r.n.as_str()), owner.get(r.g.as_str())) {
            let b = &all[i];
            if i != g && d.here(&b.file) && (inside.is_empty() || inside.contains(&b.file)) {
                general.entry(i).or_default().push((g, r));
            }
        }
    }
    let (mut edits, mut held, mut merges, mut gone, mut fixed) = (Vec::<Edit>::new(), vec![], BTreeMap::new(), BTreeMap::<usize, usize>::new(), BTreeSet::new());
    let two_way = |i: usize, g: usize| general.get(&g).is_some_and(|x| x.iter().any(|y| y.0 == i));
    // where both say the same, the one that nothing holds goes first, or the other one would become a line that cites it
    let mut turn: Vec<usize> = general.keys().copied().collect();
    if order.is_some() {
        turn.sort_by_cached_key(|&i| (find.may_go(i).is_err(), i));
    }
    for (i, list) in turn.iter().map(|i| (*i, &general[i])) {
        let mut list = list.clone();
        // the most general one first
        list.sort_by_cached_key(|(g, r)| (general.contains_key(g) && !two_way(i, *g), find.name[g].starts_with("_private."), r.t.len(), find.sees.size(find.module(*g)), *g));
        let (b, text) = (&all[i], find.texts[all[i].file.as_str()].0.clone());
        let id = |g: usize, how: &str| format!("{} {how} {}", b.id(), all[g].id());
        let names = |g: usize| [i, g].iter().flat_map(|&k| all[k].public_names()).map(String::from).collect::<Vec<_>>();
        let whole = match b.keep {
            Some(Keep::Frozen | Keep::Protected) => "frozen",
            _ if blocks.dead[i] => "nobody uses it: the kind `drop` decides",
            _ => "",
        };
        if !whole.is_empty() {
            held.push(Held { file: b.file.clone(), start: b.start, name: b.id(), why: format!("{whole} | {}", list.iter().map(|x| find.name[&x.0]).collect::<Vec<_>>().join(" / ")) });
            continue;
        }
        // every candidate with its reason: (general one, why it does not go, why it does not cite)
        let mut why: Vec<(usize, String, String)> = vec![];
        for (g, r) in &list {
            if fixed.contains(&i) || gone.contains_key(g) {
                let both = gone.get(g) == Some(&i);
                why.push((*g, if both { "the two say the same, and the other one went" } else if find.users.get(&i).is_some_and(|u| u.contains(g)) { "the general one is proved from it" } else if gone.contains_key(g) { "the general one goes itself: next run" } else { "another one cites it now: next run" }.into(), String::new()));
                continue;
            }
            match find.may_go(i).and_then(|_| find.go(i, *g, r)) {
                Ok((also, merge)) => {
                    merges.insert(format!("{}\t{}", b.file, id(*g, "->")), merge);
                    edits.push(Edit { file: b.file.clone(), start: with_prefix(&text, b.start), end: with_blank_lines(&text, b.end), id: id(*g, "->"), names: names(*g), also, lines: code_lines(find.code(i)), ..Default::default() });
                    gone.insert(i, *g);
                    fixed.insert(*g);
                    break;
                }
                Err(w) => why.push((*g, w, String::new())),
            }
        }
        if gone.contains_key(&i) {
            continue;
        }
        let mut done = false;
        for (g, r) in list.iter().filter(|x| !gone.contains_key(&x.0)) {
            match find.line(i, *g, r) {
                Ok((p, also, lines)) => {
                    merges.insert(format!("{}\t{}", p.file, id(*g, ":=")), Merge { module: all[*g].module.clone(), users: vec![(b.file.clone(), b.start)], short: vec![], more: vec![] });
                    edits.push(Edit { file: p.file, start: p.start, end: p.end, put: p.put, id: id(*g, ":="), names: names(*g), also, lines, ..Default::default() });
                    fixed.insert(*g);
                    done = true;
                    break;
                }
                Err(w) => why.iter_mut().filter(|x| x.0 == *g).for_each(|x| x.2 = w.clone()),
            }
        }
        if !done {
            let causes: Vec<String> = why.iter().map(|(_, w, n)| if n.is_empty() || n == w { w.clone() } else { format!("{w}; no citation: {n}") }).collect();
            // the one that something can still be done about comes first
            let first = causes.iter().find(|c| !crate::cause::right(c)).unwrap_or(&causes[0]).clone();
            let each: Vec<String> = why.iter().zip(&causes).map(|(x, c)| format!("{}: {c}", find.name[&x.0])).collect();
            held.push(Held { file: b.file.clone(), start: b.start, name: b.id(), why: format!("{first} | {}", each.join(" / ")) });
        }
    }
    // arguments written anew as a whole, with another changed place in them: a later run finds the second one again
    let places: Vec<(usize, Place)> = edits.iter().enumerate().flat_map(|(k, e)| e.also.iter().map(move |p| (k, p.clone()))).collect();
    let clash: BTreeSet<usize> = places.iter().filter(|(k, p)| places.iter().any(|(j, q)| j != k && q.file == p.file && q.start < p.start && p.end < q.end)).map(|x| x.0).collect();
    for k in clash.into_iter().rev() {
        let e = edits.remove(k);
        merges.remove(&e.label());
        held.push(Held { file: e.file, start: e.start, name: e.id, why: "a call stands inside the arguments of another call that changes: next run".into() });
    }
    Ok(Found { edits, held, merges, ..Default::default() })
}

/// The edits with a piece in the declaration where the error stands. `old`, `new`: the file before and now. Imports and `open` lines come in
/// and go, so the declaration is looked up by its name, not by its line.
pub fn blame(error: &Message, edits: &[&Edit], old: &str, new: &str) -> Vec<usize> {
    let name = |l: &str| (!l.starts_with([' ', '\t'])).then(|| words(l).skip_while(|w| !matches!(w.1, "theorem" | "lemma" | "def" | "abbrev" | "instance")).nth(1).map(|w| w.1.to_string())).flatten();
    let above: Vec<&str> = new.lines().take(error.line).collect();
    let Some(is) = above.iter().rev().find_map(|l| name(l)) else { return vec![] };
    let mut starts = vec![];
    let mut at = 0;
    for l in old.split_inclusive('\n') {
        if let Some(n) = name(l) {
            starts.push((at, n));
        }
        at += l.len();
    }
    let mut hit = BTreeSet::new();
    for (k, _) in starts.iter().enumerate().filter(|x| x.1.1 == is) {
        let (from, to) = (starts[k].0, starts.get(k + 1).map_or(old.len(), |x| x.0));
        let inside = |file: &str, at: usize| file == error.file && (from..to).contains(&at);
        hit.extend((0..edits.len()).filter(|&i| inside(&edits[i].file, edits[i].start) && !edits[i].put.is_empty() || edits[i].also.iter().any(|p| inside(&p.file, p.start) && !p.put.ends_with('\n'))));
    }
    hit.into_iter().collect()
}
