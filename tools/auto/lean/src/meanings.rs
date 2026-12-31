//! A short name that got a second meaning through a new import. Lean lists the meanings ("Ambiguous term"): the edits that bring the new one
//! into view are at fault. The cure: the name of its namespace leaves the `open` commands of the file, if nothing else there needs it.
use crate::{direct::Work, opens::{self, Unknown}, outside::in_parts, text::*};
use auto_general::{Res, edit::Edit, rounds::{Message, Run}, say, store};
use std::collections::{BTreeSet, HashMap, HashSet};

/// The term, and the names that Lean lists for it.
pub fn listed(text: &str) -> Option<(&str, Vec<&str>)> {
    let (head, list) = text.split_once("nterpretations:").or_else(|| text.split_once("nterpretations "))?;
    if let Some(rest) = head.strip_prefix("Ambiguous term") {
        // an entry stands two characters in, what belongs to it further
        let entry = |l: &&str| l.starts_with("  ") && !l[2..].starts_with(' ') && !l.trim().is_empty();
        return Some((rest.trim_start().split_whitespace().next()?, list.lines().filter(entry).filter_map(|l| tokens(l).next()).collect()));
    }
    let term = quoted(head).into_iter().next().filter(|_| head.to_lowercase().contains("ambiguous identifier"))?;
    Some((term, tokens(list).collect()))
}

/// Are there errors that were not there before? Lean stops at 100: what comes behind the last of a list that was cut off is not new.
pub fn worse(was: &[Message], now: &[Message]) -> bool {
    let cut = |m: &Message| m.text.starts_with("maximum number of errors");
    // Lean numbers the open places of a proof: `?m.45`
    let same = |t: &str| t.split("?m.").map(|p| p.trim_start_matches(|c: char| c.is_ascii_digit())).collect::<Vec<_>>().join("?m.");
    let old: HashSet<String> = was.iter().map(|m| same(&m.text)).collect();
    let new: Vec<bool> = now.iter().filter(|m| !cut(m)).map(|m| !old.contains(&same(&m.text))).collect();
    let behind = if was.iter().any(cut) { new.iter().rev().take_while(|x| **x).count() } else { 0 };
    new[..new.len() - behind].contains(&true)
}

impl Work<'_> {
    /// Every module that `m` sees, itself too; `more`: imports that came in.
    fn view<'b>(&'b self, m: &'b str, more: &[(usize, &'b str, &'b str)]) -> BTreeSet<&'b str> {
        let (mut seen, mut todo) = (BTreeSet::from([m]), vec![m]);
        while let Some(m) = todo.pop() {
            let new = more.iter().filter(|l| l.1 == m).map(|l| l.2);
            todo.extend(self.old.get(m).into_iter().flatten().map(String::as_str).chain(new).filter(|i| seen.insert(i)));
        }
        seen
    }

    fn declared(&self) -> &HashMap<String, HashSet<String>> {
        self.names.get_or_init(|| {
            let all: Vec<(&String, &String)> = self.all.iter().collect();
            in_parts(&all, |(m, f)| Ok((m.to_string(), opens::names(&self.before(f).map_err(|e| e.to_string())?)))).map_or_else(|_| HashMap::new(), |v: Vec<_>| v.into_iter().collect())
        })
    }

    /// The meanings that the file did not see before the run, each with the edits (numbers in `edits`) whose import brings it.
    pub fn brought(&self, error: &Message, edits: &[&Edit]) -> Vec<(String, Vec<usize>)> {
        let Some((_, listed)) = listed(&error.text) else { return vec![] };
        let of: HashMap<&str, &str> = self.all.iter().map(|(m, f)| (f.as_str(), m.as_str())).collect();
        let Some(&own) = of.get(error.file.as_str()) else { return vec![] };
        // a user that another edit takes out asks for nothing
        let mut gone = HashMap::<&str, Vec<(usize, usize)>>::new();
        edits.iter().for_each(|e| gone.entry(&e.file).or_default().push((e.start, e.end)));
        let stays = |f: &str, at: usize| !gone.get(f).is_some_and(|g| g.iter().any(|r| r.0 <= at && at < r.1));
        let mut links = vec![];
        for (i, e) in edits.iter().enumerate() {
            let Some(m) = self.plan.merges.get(&e.label()) else { continue };
            links.extend(m.users.iter().filter(|u| stays(&u.0, u.1)).filter_map(|u| Some((i, *of.get(u.0.as_str())?, m.module.as_str()))));
            links.extend(m.more.iter().filter(|u| stays(&u.0, u.1) || u.0 == e.file && (e.start..e.end).contains(&u.1)).filter_map(|u| Some((i, *of.get(u.0.as_str())?, u.2.as_str()))));
        }
        let (was, now) = (self.view(own, &[]), self.view(own, &links));
        if was.len() == now.len() {
            return vec![];
        }
        let (names, mut views) = (self.declared(), HashMap::<&str, BTreeSet<&str>>::new());
        links.retain(|l| now.contains(l.1) && !views.entry(l.1).or_insert_with(|| self.view(l.1, &[])).contains(l.2));
        let mut out = vec![];
        for short in listed {
            let full = short.strip_prefix("_root_.");
            let holds = |m: &&&str| names.get(**m).is_some_and(|n| full.map_or_else(|| n.iter().any(|n| ends(n, short)), |f| n.contains(f)));
            if was.iter().any(|m| holds(&m)) {
                continue;
            }
            let new: Vec<&str> = now.iter().filter(holds).copied().collect();
            let guilty: BTreeSet<usize> = links.iter().filter(|l| new.iter().any(|m| views.entry(l.2).or_insert_with(|| self.view(l.2, &[])).contains(m))).map(|l| l.0).collect();
            let name = full.map(String::from).or_else(|| new.iter().flat_map(|m| &names[*m]).find(|n| ends(n, short)).cloned());
            if let Some(name) = name.filter(|_| !guilty.is_empty()) {
                out.push((name, guilty.into_iter().collect()));
            }
        }
        out
    }

    /// Takes namespaces out of the `open` commands of red files, where they bring a second meaning and nothing else that the text names. True: one more try.
    pub fn close(&mut self, run: &Run, without: &[usize], red: &[String]) -> Res<bool> {
        let on: Vec<&Edit> = run.active(without).into_iter().map(|i| &run.edits[i]).collect();
        let mut new = vec![];
        for file in red {
            let (mut said, mut text) = (BTreeSet::new(), None);
            for e in self.errors(file).into_iter().filter(|e| listed(&e.text).is_some()) {
                if !said.insert(e.text.clone()) {
                    continue;
                }
                let term = listed(&e.text).map_or("", |x| x.0);
                for (name, guilty) in self.brought(&e, &on) {
                    let Some(space) = name.strip_suffix(term).and_then(|s| s.strip_suffix('.')) else { continue };
                    let known = |c: &Unknown| c.file == *file && c.name == space;
                    if self.plan.refused.contains(&(file.clone(), space.into())) || self.plan.closed.iter().chain(&new).any(known) {
                        continue;
                    }
                    let text = match &text { Some(t) => t, None => text.insert(self.before(file)?) };
                    if self.needed(file, text, space) || opens::closed(text, space).is_none() {
                        continue;
                    }
                    say(format!("{file}:{}: `{term}` has a second meaning, {name}: `{space}` leaves the `open`", e.line));
                    new.extend(guilty.iter().map(|&i| Unknown { file: file.clone(), name: space.into(), with: vec![on[i].label()] }));
                }
            }
        }
        let some = !new.is_empty();
        self.plan.closed.extend(new);
        if some {
            store::write(&format!("{}/run-plan.json", self.tree.state), &self.plan)?;
        }
        Ok(some)
    }

    /// Does the untouched text write a name that it can have only by opening this namespace? A plain `open X` opens every `..X`, `p2m_open` only X.
    /// What the text exports from there has a name of its own.
    fn needed(&self, file: &str, text: &str, space: &str) -> bool {
        let (names, plain) = (self.declared(), !text.contains("p2m_open \""));
        let code = blank(text);
        let (words, own_name): (HashSet<&str>, _) = (tokens(&code).flat_map(prefixes).collect(), opens::exported(text, space));
        let Some(own) = self.all.iter().find(|x| x.1 == file).map(|x| x.0) else { return true };
        self.view(own, &[]).into_iter().filter_map(|m| names.get(m)).flatten().any(|n| {
            let rest = n.strip_prefix(space).and_then(|r| r.strip_prefix('.')).or_else(|| n.split_once(&format!(".{space}.")).filter(|_| plain).map(|x| x.1));
            rest.is_some_and(|r| words.contains(r) && !own_name.contains(r))
        })
    }

    /// What was closed since `from` in these files is open again, for good.
    pub fn reopen(&mut self, from: usize, files: &BTreeSet<String>) -> Res {
        if files.is_empty() {
            return Ok(());
        }
        let new = self.plan.closed.split_off(from);
        for c in new {
            if files.contains(&c.file) {
                self.plan.refused.insert((c.file, c.name));
            } else {
                self.plan.closed.push(c);
            }
        }
        say(format!("did not help, open again: {}", files.iter().cloned().collect::<Vec<_>>().join(" ")));
        store::write(&format!("{}/run-plan.json", self.tree.state), &self.plan)
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn meanings_in_both_forms() {
        let term = "Ambiguous term\n  eq_x\nPossible interpretations:\n  N.eq_x\n    v : (a = b) ∨ v = N.x\n  \n  _root_.A.N.eq_x v : c";
        assert_eq!(super::listed(term), Some(("eq_x", vec!["N.eq_x", "_root_.A.N.eq_x"])));
        assert_eq!(super::listed("ambiguous identifier `x`, possible interpretations: [A.x, B.x]"), Some(("x", vec!["A.x", "B.x"])));
        assert_eq!(super::listed("unsolved goals\nx : A.b"), None);
    }

    #[test]
    fn behind_the_hundredth_error_nothing_is_new() {
        let list = |texts: &[&str]| texts.iter().map(|t| super::Message { file: String::new(), line: 1, text: t.to_string() }).collect::<Vec<_>>();
        let (cut, whole) = (list(&["a ?m.4", "twice", "maximum number of errors (100)"]), list(&["a ?m.4", "twice"]));
        assert!(!super::worse(&cut, &list(&["a ?m.51", "b", "c"])));
        assert!(super::worse(&cut, &list(&["b", "a ?m.5"])));
        assert!(super::worse(&whole, &list(&["a ?m.4", "b"])));
        assert!(!super::worse(&whole, &list(&["a ?m.7"])));
    }
}
