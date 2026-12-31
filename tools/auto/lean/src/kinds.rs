//! The kinds of edits. A kind has `edits`: its finds, and how many it left alone for what reason; and `blame`: the edits that
//! a message of Lean points to.
use crate::{
    blocks::{Blocks, Keep},
    direct::{Held, word_place},
    simp,
    text::*,
    tree::{Direct, Tree},
};
use auto_general::{
    Res,
    edit::{Edit, Place, Places},
    rounds::Message,
};
use std::collections::{BTreeMap, BTreeSet, HashMap};

#[derive(Clone, Copy, PartialEq)]
pub enum Kind {
    /// Deletes declarations that nobody uses, with their docstring, attributes, `open ... in` and comment lines above.
    DeleteUnused,
    /// Removes the `simp` arguments that Lean's own linter calls unused (from the messages that Lake keeps).
    SimpArgs,
    /// Deletes all that nothing uses in a block of a large repository, with the words that name it in `attribute [-simp]` and
    /// `p2m_export`.
    Drop,
    /// Of declarations that are the same one stays, and the proof behind a wrapper gets its name (merge.rs).
    Dedup,
    /// Takes arguments that nobody reads out of theorems (assume.rs).
    Assume,
    /// Asks for a weaker class in theorems where one will do (weaken.rs). Never part of anything else: only when named.
    Weaken,
    /// Special cases of a more general theorem go, or cite it (cover.rs).
    Cover,
}

pub type Left = BTreeMap<String, usize>;
/// (file, name of the declaration or line): what to look at; None: everything.
pub type Wanted = Option<BTreeSet<(String, String)>>;

impl Kind {
    pub fn parse(name: &str) -> Res<Kind> {
        match name {
            "delete-unused" => Ok(Kind::DeleteUnused),
            "simp-args" => Ok(Kind::SimpArgs),
            "drop" => Ok(Kind::Drop),
            "dedup" => Ok(Kind::Dedup),
            "assume" => Ok(Kind::Assume),
            "weaken" => Ok(Kind::Weaken),
            "cover" => Ok(Kind::Cover),
            _ => Err(format!("unknown kind {name}: delete-unused | simp-args | drop | dedup | assume | weaken | cover").into()),
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            Kind::DeleteUnused => "delete-unused",
            Kind::SimpArgs => "simp-args",
            Kind::Drop => "drop",
            Kind::Dedup => "dedup",
            Kind::Assume => "assume",
            Kind::Weaken => "weaken",
            Kind::Cover => "cover",
        }
    }

    /// The command it belongs to, the word a profile uses for it. Each has its own duty of proof:
    /// delete: no file that asks for a deleted name may be left uncompiled; merge, simp: the changed proofs run again; assume, weaken: the callers too.
    pub fn a_move(self) -> &'static str {
        match self {
            Kind::DeleteUnused | Kind::Drop => "delete",
            Kind::Dedup | Kind::Cover => "merge",
            Kind::SimpArgs => "simp",
            Kind::Assume => "assume",
            Kind::Weaken => "weaken",
        }
    }

    pub fn edits(self, tree: &Tree, blocks: &Blocks, inside: &str, wanted: &Wanted, try_simp: bool) -> Res<(Vec<Edit>, Left)> {
        match self {
            Kind::DeleteUnused => delete_unused(tree, blocks, inside, wanted, try_simp),
            Kind::SimpArgs => simp_args(tree, blocks, inside, wanted),
            Kind::Drop | Kind::Dedup | Kind::Assume | Kind::Weaken | Kind::Cover => Err("`drop`, `dedup`, `assume` and `weaken` need `direct` in config.json".into()),
        }
    }

    pub fn blame(self, error: &Message, edits: &[&Edit]) -> Vec<usize> {
        match self {
            Kind::DeleteUnused => {
                let quoted: Vec<&str> = quoted(&error.text);
                let names: BTreeSet<&str> = quoted.iter().flat_map(|q| tokens(q)).flat_map(prefixes).collect();
                let hit = |test: &dyn Fn(&str, &str) -> bool| -> Vec<usize> {
                    (0..edits.len()).filter(|&i| edits[i].names.iter().any(|n| names.iter().any(|w| test(n, w)))).collect()
                };
                let named = hit(&ends);
                if named.is_empty() && error.text.contains("namespace") {
                    // its last declaration went: one is enough
                    return hit(&|n, w| format!(".{n}").contains(&format!(".{w}."))).pop().into_iter().collect();
                }
                named
            }
            Kind::Drop | Kind::Dedup | Kind::Cover => {
                let last = |e: &Edit, w: &str| e.names.iter().any(|n| ends(n, w));
                for w in quoted(&error.text).into_iter().chain(bare(&error.text)).flat_map(tokens).map(|w| w.trim_start_matches("_root_.")) {
                    // the longest beginning that is the name of something deleted
                    let hit = prefixes(w).map(|w| (0..edits.len()).filter(|&i| last(edits[i], w)).collect::<Vec<_>>()).find(|h| !h.is_empty());
                    if let Some(hit) = hit {
                        // many copies go into one: those that changed this file come first
                        let here: Vec<usize> = hit.iter().copied().filter(|&i| edits[i].file == error.file || edits[i].also.iter().any(|p| p.file == error.file)).collect();
                        return if self != Kind::Drop && !here.is_empty() { here } else { hit };
                    }
                    if error.text.contains("nknown namespace") {
                        // its last declaration went: the smallest one is enough
                        let inside = |e: &Edit| e.names.iter().any(|n| format!(".{n}").contains(&format!(".{w}.")));
                        return (0..edits.len()).filter(|&i| inside(edits[i])).min_by_key(|&i| edits[i].end - edits[i].start).into_iter().collect();
                    }
                }
                // the one that stays, where the message shows it: ID is `gone -> stays` or `foo := @stays`
                let stays = |e: &Edit| e.id.split_once(" -> ").or_else(|| e.id.split_once(" := @")).map(|x| x.1.to_string());
                let shown: Vec<&str> = match () {
                    _ if error.text.contains("already been declared") => quoted(&error.text),
                    _ if error.text.starts_with("Type mismatch\n") => error.text.lines().nth(1).and_then(|l| tokens(l).next()).into_iter().filter(|w| w.contains('.')).collect(),
                    _ => vec![],
                };
                let here = |e: &Edit| e.file == error.file || e.also.iter().any(|p| p.file == error.file);
                (0..edits.len()).filter(|&i| here(edits[i]) && stays(edits[i]).is_some_and(|n| shown.iter().any(|w| ends(&n, w.trim_start_matches("_root_."))))).collect()
            }
            Kind::Assume | Kind::Weaken => vec![], // by its place: direct.rs
            // The last edit at or above the place, at most 60 lines away.
            Kind::SimpArgs => {
                let near = |e: &Edit| e.file == error.file && e.now <= error.line && error.line - e.now <= 60;
                (0..edits.len()).filter(|&i| near(edits[i])).max_by_key(|&i| edits[i].now).into_iter().collect()
            }
        }
    }
}

fn delete_unused(tree: &Tree, blocks: &Blocks, inside: &str, wanted: &Wanted, try_simp: bool) -> Res<(Vec<Edit>, Left)> {
    let (all, mut left) = (&blocks.all, Left::new());
    let dead = if try_simp { blocks.dead_with_simp() } else { blocks.dead.clone() };
    let mut chosen: BTreeSet<usize> = (0..all.len()).filter(|&i| dead[i] && all[i].file.starts_with(inside)).collect();
    if let Some(wanted) = wanted {
        // Those asked for, then the helpers that only they use.
        let mut users = HashMap::<usize, BTreeSet<usize>>::new();
        for (i, b) in all.iter().enumerate() {
            b.uses.iter().chain(&b.text_uses).for_each(|&u| _ = users.entry(u).or_default().insert(i));
        }
        let place: HashMap<(&str, &str), usize> = all.iter().enumerate().flat_map(|(i, b)| b.names.iter().map(move |n| ((b.file.as_str(), public(n)), i))).collect();
        let asked: BTreeSet<Option<usize>> = wanted.iter().map(|(f, n)| place.get(&(f.as_str(), n.as_str())).copied()).collect();
        let missing = wanted.iter().filter(|(f, n)| !place.contains_key(&(f.as_str(), n.as_str()))).count();
        if missing > 0 {
            left.insert("not found in the compiled files".into(), missing);
        }
        let asked: BTreeSet<usize> = asked.into_iter().flatten().collect();
        for &i in asked.difference(&chosen) {
            let why = match &all[i].keep {
                Some(k) if try_simp && !all[i].simp && !all[i].attributes.is_empty() => format!("kept: {k}: {} {}", all[i].kind, all[i].attributes),
                Some(k) if !(try_simp && all[i].simp) => format!("kept: {k}"),
                _ if dead[i] => "outside the folder".into(),
                _ if !users[&i].iter().any(|&u| all[u].uses.contains(&i)) => "named in the source text only (`simp` list, `open ... in`, ...)".into(),
                _ => "used".into(),
            };
            *left.entry(why).or_default() += 1;
        }
        let some = std::mem::take(&mut chosen);
        chosen = &some & &asked;
        loop {
            let more: Vec<_> = some.difference(&chosen).copied().filter(|i| users.get(i).is_some_and(|u| u.is_subset(&chosen))).collect();
            if more.is_empty() {
                break;
            }
            chosen.extend(more);
        }
    }
    let mut out = vec![];
    for b in chosen.iter().map(|&i| &all[i]) {
        let text = tree.read(&b.file)?;
        let (start, end) = (with_prefix(&text, b.start), with_blank_lines(&text, b.end));
        let names: Vec<String> = b.public_names().into_iter().map(String::from).collect();
        let needs = b.uses.union(&b.text_uses).filter(|u| chosen.contains(u)).map(|&u| all[u].label()).collect();
        let mark = if !b.simp { "" } else if b.quiet { "@[simp], true by definition" } else { "@[simp]" }.to_string();
        out.push(Edit { file: b.file.clone(), start, end, id: b.id(), names, needs, mark, quiet: b.simp && b.quiet, lines: text[start..end].matches('\n').count(), ..Default::default() });
    }
    Ok((out, left))
}

/// What is not reached in the block; with `inside`, only declarations of these files.
pub fn drop_unused(tree: &Tree, blocks: &Blocks, d: &Direct, inside: &BTreeSet<String>) -> Res<(Vec<Edit>, Vec<Held>)> {
    let all = &blocks.all;
    let here = |i: usize| d.within(&all[i].file);
    // Those that would go but for a reason of their own: what is outside, an instance or true by definition is not worth a row.
    let held = all.iter().filter(|b| d.within(&b.file)).filter_map(|b| match &b.keep {
        Some(k @ (Keep::Frozen | Keep::Kind(_) | Keep::Attribute | Keep::Named | Keep::Example)) if !b.used => Some(Held { file: b.file.clone(), start: b.start, name: b.id(), why: k.to_string() }),
        _ => None,
    });
    let held = held.collect();
    let mut chosen: BTreeSet<usize> = (0..all.len()).filter(|&i| blocks.dead[i] && here(i) && (inside.is_empty() || inside.contains(&all[i].file))).collect();
    // In a part, a declaration can have users that stay for now.
    while let Some(used) = Some((0..all.len()).filter(|i| !chosen.contains(i)).flat_map(|i| all[i].uses.iter().chain(&all[i].text_uses)).filter(|u| chosen.contains(u)).copied().collect::<Vec<_>>()).filter(|u| !u.is_empty()) {
        used.iter().for_each(|u| _ = chosen.remove(u));
    }
    let mut texts = BTreeMap::<&str, String>::new();
    for file in all.iter().map(|b| b.file.as_str()).filter(|f| !f.is_empty()).collect::<BTreeSet<_>>() {
        texts.insert(file, tree.read(file)?);
    }
    let mut exported = HashMap::<usize, Vec<Place>>::new();
    for (w, b) in blocks.exports.iter().flatten().filter_map(|(w, b)| Some((w, b.filter(|b| chosen.contains(b))?))) {
        exported.entry(b).or_default().push(word_place(&texts[w.file.as_str()], &w.file, w.start, w.end));
    }
    for (w, b) in blocks.aliases.iter().filter(|x| chosen.contains(&x.1)) {
        exported.entry(*b).or_default().push(Place { file: w.file.clone(), start: w.start, end: w.end, put: String::new() });
    }
    let edits = chosen.iter().map(|&i| {
        let (b, text) = (&all[i], &texts[all[i].file.as_str()]);
        let (start, end) = (with_prefix(text, b.start), with_blank_lines(text, b.end));
        let mut also: Vec<Place> = b.words.iter().map(|w| word_place(&texts[w.file.as_str()], &w.file, w.start, w.end)).collect();
        also.extend(exported.remove(&i).unwrap_or_default());
        Edit {
            file: b.file.clone(), start, end, also, id: b.id(),
            names: b.public_names().into_iter().map(String::from).collect(),
            needs: b.uses.union(&b.text_uses).filter(|u| chosen.contains(u)).map(|&u| all[u].label()).collect(),
            mark: if b.simp { "@[simp]".into() } else { String::new() },
            quiet: b.simp, // used by an `example`, it leaves no trace
            lines: text[start..end].matches('\n').count(),
            ..Default::default()
        }
    });
    Ok((edits.collect(), held))
}

fn simp_args(tree: &Tree, blocks: &Blocks, inside: &str, wanted: &Wanted) -> Res<(Vec<Edit>, Left)> {
    let (mut out, mut left) = (BTreeMap::<(String, usize), Edit>::new(), Left::new());
    for (m, path) in tree.modules().into_iter().filter(|x| x.1.starts_with(inside)) {
        let (text, log) = (tree.read(&path)?, tree.trace(&m).1);
        let places = Places::new(&text);
        for (_, message) in log {
            // FILE:LINE:COLUMN: This simp argument is unused:\n  ARGUMENT\n\nHint ...
            let Some((at, rest)) = message.split_once(": This simp argument is unused:") else { continue };
            let mut at = at.rsplit(':').map(|n| n.parse::<usize>().ok());
            let (Some(column), Some(line)) = (at.next().flatten(), at.next().flatten()) else { continue };
            let argument = rest.trim_start().split("\n\n").next().unwrap_or("").trim_end();
            if wanted.as_ref().is_some_and(|w| !w.contains(&(path.clone(), line.to_string()))) {
                continue;
            }
            let Some((start, end)) = simp::find_simp_call(&text, places.chars(line, column)) else {
                *left.entry("the brackets were not found".into()).or_default() += 1;
                continue;
            };
            let e = out.entry((path.clone(), start)).or_insert_with(|| {
                let within: Vec<String> = blocks.around(&path, start).iter().flat_map(|b| b.public_names()).map(String::from).collect();
                let id = format!("{}:", within.first().map_or(&path, |n| n));
                Edit { file: path.clone(), start, end, put: text[start..end].into(), within, id, ..Default::default() }
            });
            match simp::remove_arg(&e.put, argument) {
                Some(new) => {
                    e.put = format!("[{}", new[1..].trim_start_matches(' '));
                    e.names.push(format!("{path}:{line} {argument}"));
                    e.id += &format!(" {argument}");
                }
                None => *left.entry("the argument was not found".into()).or_default() += 1,
            }
        }
        for e in out.values_mut().filter(|e| e.file == path && e.put[1..e.put.len() - 1].trim().is_empty()) {
            e.put.clear(); // `simp []` is written `simp`
            if text[..e.start].ends_with(' ') {
                e.start -= 1;
            }
        }
    }
    Ok((out.into_values().filter(|e| !e.names.is_empty()).collect(), left))
}
