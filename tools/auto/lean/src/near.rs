//! Which edits stand near a failing place: by what its declaration and the message name, before anything is compiled.
use crate::text::{prefixes, tokens};
use auto_general::{Res, edit::Edit, rounds::{Message, Run}, store};
use std::{collections::HashSet, fs};

/// The declaration at `line`: from the last line that begins at the margin with a word or `@` to the next one.
fn block(text: &str, line: usize) -> &str {
    let (mut at, mut start, mut end) = (0, 0, text.len());
    for (k, l) in text.split_inclusive('\n').enumerate() {
        if l.starts_with(|c: char| c.is_ascii_lowercase() || c == '@') {
            if k + 1 <= line { start = at } else { end = at; break }
        }
        at += l.len();
    }
    &text[start..end]
}

/// Where no line is known: the first line of the declaration that has most of the message's names in it.
fn guessed_line(text: &str, message: &str) -> usize {
    let said: HashSet<&str> = tokens(message).filter(|t| t.chars().count() > 2).collect();
    let starts: Vec<usize> = text.lines().enumerate().filter(|(_, l)| l.starts_with(|c: char| c.is_ascii_lowercase() || c == '@')).map(|x| x.0 + 1).collect();
    starts.into_iter().max_by_key(|&l| (tokens(block(text, l)).collect::<HashSet<_>>().intersection(&said).count(), std::cmp::Reverse(l))).unwrap_or(0)
}

/// All that the errors of a file point to: the first of each error, then the second of each, and so on.
pub fn likely(edits: &[Edit], errors: &[Message], text: &str) -> Vec<usize> {
    let lists: Vec<Vec<usize>> = errors.iter().take(8).map(|e| {
        let line = if e.line == 0 { guessed_line(text, &e.text) } else { e.line };
        rank(edits, &e.file, line, &e.text, text).into_iter().map(|x| x.1).collect()
    }).collect();
    let mut out = vec![];
    for k in 0..lists.iter().map(Vec::len).max().unwrap_or(0) {
        for i in lists.iter().filter_map(|l| l.get(k)) {
            if !out.contains(i) { out.push(*i) }
        }
    }
    out
}

/// After something went back: the edits that rest on it. They need it, name it, or have a name that begins with its name (`pair`: `pair.fst`, `pair_fst`).
pub fn followers(edits: &[Edit]) -> Vec<usize> {
    let back: Vec<&Edit> = edits.iter().filter(|e| e.taken_back.is_some()).collect();
    let labels: HashSet<String> = back.iter().map(|e| e.label()).collect();
    let gone: HashSet<&str> = back.iter().flat_map(|e| &e.names).map(String::as_str).filter(|n| n.chars().count() > 2).collect();
    // every beginning of a name that ends before `.` or `_`, and the name itself
    let rests = |n: &str| gone.contains(n) || n.char_indices().any(|(k, c)| (c == '.' || c == '_') && gone.contains(&n[..k]));
    if back.is_empty() { return vec![] }
    (0..edits.len()).filter(|&i| {
        let e = &edits[i];
        e.on() && (e.needs.iter().any(|n| labels.contains(n)) || e.names.iter().any(|n| rests(n)) || tokens(&e.put).chain(tokens(&e.id)).any(rests))
    }).collect()
}

/// `auto suspects STATE...`: the finished searches of old runs: the place of the edit at fault among the likely ones, and the tries with and without these.
/// The record has only the start of the message and no line, so the failing declaration is guessed: a run knows more.
pub fn measure(states: &[String]) -> Res {
    println!("state\tedits\tat fault\tplaces\ttries before\ttries after\tfile\tmessage");
    for state in states {
        let tree = crate::tree::Tree::open(state)?;
        let mut found = std::collections::BTreeMap::<String, Vec<(String, String)>>::new();
        for l in fs::read_to_string(format!("{state}/record.tsv"))?.lines() {
            let l: Vec<&str> = l.split('\t').collect();
            if l.len() > 8 && l[8].contains("found by halving, ") && !l[8].contains("needed by what is put back") {
                let text = l[8].split_once("found by halving, ").map_or("", |x| x.1);
                found.entry(text.chars().take(200).collect()).or_default().push((l[3].into(), l[4].into()));
            }
        }
        let path = if fs::exists(format!("{state}/run.json"))? { format!("{state}/run.json") } else {
            fs::read_dir(state)?.flatten().map(|e| e.path().to_string_lossy().into_owned()).filter(|p| p.contains("/done-")).max().ok_or("no run")?
        };
        for (text, rows) in found {
            let mut run: Run = store::read(&path)?;
            let Some((file, message)) = text.split_once(": ") else { continue };
            let bad: Vec<usize> = (0..run.edits.len()).filter(|&i| rows.iter().any(|r| r.0 == run.edits[i].file && r.1 == run.edits[i].id.split_whitespace().collect::<Vec<_>>().join(" "))).collect();
            for &i in &bad { run.edits[i].taken_back = None }
            let now = tree.read(file).unwrap_or_default();
            let order = likely(&run.edits, &[Message { file: file.into(), line: 0, text: message.into() }], &now);
            let work = |plan| crate::direct::for_measuring(&tree, plan);
            // only what stands in the file or below it can be tried
            let near = work(state)?.near(&run, file)?;
            let order: Vec<usize> = order.into_iter().filter(|i| near.contains(i)).collect();
            let places: Vec<String> = bad.iter().map(|b| order.iter().position(|o| o == b).map_or("-".into(), |p| (p + 1).to_string())).collect();
            let before = auto_general::rounds::tries_for(work(state)?, &run, file, &[], &bad)?;
            let after = auto_general::rounds::tries_for(work(state)?, &run, file, &order, &bad)?;
            println!("{state}\t{}\t{}\t{}\t{before}\t{after}\t{file}\t{}", near.len(), bad.len(), places.join(","), message.chars().take(90).collect::<String>());
        }
    }
    Ok(())
}

/// (points, edit), the most suspect first; without those that nothing points to.
pub fn rank(edits: &[Edit], file: &str, line: usize, message: &str, now: &str) -> Vec<(usize, usize)> {
    let here = block(now, line);
    let set = |t: &str| tokens(t).flat_map(|w| [w.to_string(), w.rsplit('.').next().unwrap_or(w).to_string()]).collect::<HashSet<String>>();
    let (said, used) = (set(message), set(here));
    let mut out: Vec<(usize, usize)> = edits.iter().enumerate().filter(|x| x.1.on()).filter_map(|(i, e)| {
        let mut names: Vec<&str> = e.names.iter().map(String::as_str).chain(tokens(&e.put).filter(|t| t.contains('.'))).chain(tokens(&e.id).filter(|t| t.contains('.'))).collect();
        names.sort();
        names.dedup();
        let points = names.iter().map(|n| {
            let last = n.rsplit('.').next().unwrap_or(n);
            let owner = prefixes(n).filter(|p| p.len() < n.len()).last().is_some_and(|p| said.contains(p) || used.contains(p));
            // a short last part (`mk`, `ext`) says little
            let w = match last.chars().count() { 0..3 => 0, 3..5 => 1, _ => 2 };
            4 * w * said.contains(last) as usize + 3 * w * used.contains(last) as usize + owner as usize
        }).max().unwrap_or(0);
        let places = e.also.iter().any(|p| p.file == file) as usize + (e.file == file) as usize;
        (points > 0 || places > 0).then_some((points + 2 * places + e.quiet as usize, i))
    }).collect();
    out.sort_by_key(|x| (std::cmp::Reverse(x.0), x.1));
    out
}

/// For an alarm: how many edits something points to, and the first three.
pub fn near(state: &str, file: &str, line: usize, message: &str) -> String {
    let config: serde_json::Value = store::read(&format!("{state}/config.json")).unwrap_or_default();
    let (Ok(run), Some(tree)) = (store::read::<Run>(&format!("{state}/run.json")), config["tree"].as_str()) else { return String::new() };
    let text = fs::read_to_string(format!("{tree}/{}/{file}", config["src"].as_str().unwrap_or("."))).unwrap_or_default();
    let all = rank(&run.edits, file, line, message, &text);
    let own = run.edits.iter().filter(|e| e.on() && e.file == file).count();
    format!(" | {own} edits in the file; most suspect of {}: {}", all.len(), all.iter().take(3).map(|x| run.edits[x.1].id.chars().take(120).collect::<String>()).collect::<Vec<_>>().join("; "))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn what_rests_on_one_that_went_back_follows_it() {
        let edit = |name: &str, put: &str, needs: &[&str]| Edit { file: "F.lean".into(), names: vec![name.into()], id: name.into(), put: put.into(), needs: needs.iter().map(|n| format!("F.lean\t{n}")).collect(), ..Default::default() };
        let mut edits = vec![edit("A.pair", "", &[]), edit("A.pair_fst", "", &[]), edit("A.pair.snd", "", &[]), edit("A.pairing", "", &[]), edit("B.x", "exact A.pair_fst", &[]), edit("B.y", "", &["A.pair"]), edit("B.z", "", &[])];
        assert_eq!(edits[0].label(), "F.lean\tA.pair");
        assert!(followers(&edits).is_empty());
        edits[0].taken_back = Some(auto_general::settings::Cause::Compile);
        assert_eq!(followers(&edits), [1, 2, 4, 5]);
    }
}
