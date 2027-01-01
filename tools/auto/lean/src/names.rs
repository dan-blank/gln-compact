//! Asks before a compile whether the names in the new texts still mean the same (names/, in Lean), and writes the full name where a short one does
//! not (`--cure`). Off without `--names`. A cure is kept in the plan by its line, so it is written anew with the text in every round.
use crate::{direct::{Held, Work}, merge::{missing, with_imports}, opens::Unknown};
use auto_general::{Res, rounds::Run, say};
use serde::{Deserialize, Serialize};
use std::{collections::{BTreeMap, BTreeSet, HashMap, HashSet}, fs, process::Command};

#[derive(Serialize, Deserialize, Clone, PartialEq, Debug)]
pub(crate) struct Cure {
    pub file: String,
    /// The line without this cure, and which one of the equal lines.
    pub line: String,
    pub nth: usize,
    /// In characters.
    pub column: usize,
    pub old: String,
    pub new: String,
    pub import: Option<String>,
    /// Labels of the edits that made it necessary; it stays as long as one of them does.
    pub with: Vec<String>,
    pub round: usize,
}

struct Found { kind: String, file: String, line: usize, column: usize, text: String, want: String, got: String, cure: String,
    /// What can have caused it: these go if there is no cure.
    edits: Vec<usize>,
    /// Not empty: no cause was found. Then `edits` is empty too, and these change the file, the nearest first.
    near: Vec<usize> }

/// The cures of one round, last place first, so that columns stay right.
fn write(text: &str, cures: &[&Cure]) -> String {
    let mut lines: Vec<String> = text.split('\n').map(String::from).collect();
    let mut at = HashMap::<&str, Vec<usize>>::new();
    text.split('\n').enumerate().for_each(|(i, l)| at.entry(l).or_default().push(i));
    let mut cures = cures.to_vec();
    cures.sort_by_key(|c| std::cmp::Reverse(c.column));
    for c in cures {
        let Some(&i) = at.get(c.line.as_str()).and_then(|a| a.get(c.nth)) else { continue };
        let byte = lines[i].char_indices().nth(c.column).map_or(lines[i].len(), |x| x.0);
        if lines[i][byte..].starts_with(&c.old) {
            lines[i].replace_range(byte..byte + c.old.len(), &c.new);
        }
    }
    lines.join("\n")
}

impl Work<'_> {
    pub(crate) fn cured(&self, on: &HashSet<String>, texts: &mut BTreeMap<String, String>, within: Option<&BTreeSet<String>>, old: impl Fn(&str) -> Res<String>) -> Res {
        let mut by = BTreeMap::<(usize, &str), Vec<&Cure>>::new();
        self.plan.cures.iter().filter(|c| within.is_none_or(|w| w.contains(&c.file))).filter(|c| c.with.iter().any(|w| on.contains(w))).for_each(|c| by.entry((c.round, &c.file)).or_default().push(c));
        for ((_, file), cures) in by {
            let text = texts.remove(file).map_or_else(|| old(file), Ok)?;
            let more: BTreeSet<String> = cures.iter().filter_map(|c| c.import.clone()).collect();
            let module = file.trim_end_matches(".lean").replace('/', ".");
            let new = write(&text, &cures);
            texts.insert(file.into(), with_imports(&new, &missing(&self.plan.imports, &module, more)).0);
        }
        Ok(())
    }

    fn ask_names(&self, run: &Run, without: &[usize], texts: &BTreeMap<String, String>, old: impl Fn(&str) -> Res<String>) -> Res<Vec<Found>> {
        let (dir, out) = (format!("{}/names", self.tree.state), &self.direct.out);
        let kept = format!("{dir}/old");
        let from = if fs::exists(&kept)? { &kept } else { out };
        let _ = fs::remove_dir_all(format!("{dir}/new"));
        let mut job = String::new();
        for (m, f) in &self.all {
            let was = if from == &kept { format!("{}/before/{f}", self.tree.state) } else { self.tree.full(f) };
            let mut new = "-".to_string();
            if let Some(t) = texts.get(f) && *t != old(f)? {
                new = format!("{dir}/new/{f}");
                fs::create_dir_all(new.rsplit_once('/').map_or("", |x| x.0))?;
                auto_general::store::rough(&new, t)?;
            }
            job += &format!("file\t{m}\t{was}\t{new}\t{from}/ilean/{m}.ilean\n");
        }
        for e in run.active(without).into_iter().map(|i| &run.edits[i]) {
            if let [a, b] = e.id.split(" -> ").collect::<Vec<_>>()[..] {
                // it goes in this module only: another file may have a private one of the same name
                let own = e.file.trim_end_matches(".lean").replace('/', ".");
                let to = self.plan.merges.get(&e.label()).map_or(own.clone(), |m| m.module.clone());
                job += &format!("map\t{a}\t{b}\t{own}\t{to}\n");
            }
            e.names.iter().skip(1).for_each(|x| job += &format!("kept\t{x}\nsame\t{}\t{x}\n", e.names[0]));
        }
        fs::create_dir_all(&dir)?;
        auto_general::store::rough(format!("{dir}/job.tsv"), job)?;
        let lean = self.direct.lean.trim_end_matches("/bin/lean");
        let path = std::iter::once(format!("{from}/lib")).chain(self.direct.packages.iter().cloned()).collect::<Vec<_>>().join(":");
        let said = Command::new("bwrap").args(["--unshare-net", "--unshare-pid", "--die-with-parent", "--ro-bind", "/", "/", "--dev", "/dev", "--proc", "/proc"]).args(auto_general::hide()).args(["--bind", &dir, &dir])
            .args(["--setenv", "LEAN_PATH", &path, "--setenv", "LD_LIBRARY_PATH", &format!("{lean}/lib/lean:{lean}/lib"), "--setenv", "PATH", &format!("{lean}/bin:/usr/bin:{}", std::env::var("PATH").unwrap_or_default())])
            .args(["nice", "-n", "19", concat!(env!("CARGO_MANIFEST_DIR"), "/../names/resolve"), &format!("{dir}/job.tsv"), &format!("{dir}/found.tsv")]).output()?;
        if !said.status.success() {
            return Err(format!("the name check broke off: {}", crate::tree::tail(&String::from_utf8_lossy(&said.stderr))).into());
        }
        say(format!("names: {}", String::from_utf8_lossy(&said.stdout).lines().last().unwrap_or("")));
        let on = run.active(without);
        let merge = |i: usize| self.plan.merges.get(&run.edits[i].label());
        // where an edit changes a file: its bytes there in the untouched text
        let place = |i: usize, f: &str| {
            let e = &run.edits[i];
            let own = (e.file == f).then_some(e.start).into_iter().chain(e.also.iter().filter(|p| p.file == f).map(|p| p.start));
            own.chain(merge(i).into_iter().flat_map(|m| m.users.iter().filter(|u| u.0 == f).map(|u| u.1))).collect::<Vec<_>>()
        };
        let imports = |i: usize, file: &str, module: &str| merge(i).is_some_and(|m| m.module == module && m.users.iter().any(|u| u.0 == file) || m.more.iter().any(|u| u.0 == file && u.2 == module));
        let mut rows = vec![];
        for l in fs::read_to_string(format!("{dir}/found.tsv"))?.lines() {
            let w: Vec<&str> = l.split('\t').collect();
            if w.len() < 11 || w[0] == "no ilean" { continue }
            let file = self.all.get(w[1]).cloned().unwrap_or_default();
            let line: usize = w[2].parse()?;
            let named = |n: &str, gone: bool| -> Vec<usize> {
                on.iter().copied().filter(|&i| run.edits[i].names.iter().take(if gone { 1 } else { usize::MAX }).any(|x| x.trim_start_matches('@') == n) && !n.is_empty()).collect()
            };
            // the name or what it stands under
            let removed = |mut n: &str| loop {
                let v = named(n, true);
                match n.rsplit_once('.') { Some((up, _)) if v.is_empty() => n = up, _ => break v }
            };
            let here = |v: Vec<usize>| -> Vec<usize> { v.into_iter().filter(|&i| !place(i, &file).is_empty()).collect() };
            // each new import line that brings a name into the way: the merges that ask for it
            let mut brought: Vec<Vec<usize>> = w[10].split(';').filter(|g| !g.is_empty()).map(|g| {
                let mut all: Vec<usize> = g.split(',').filter_map(|e| e.split_once('>')).flat_map(|(a, b)| {
                    let f = self.all.get(a).cloned().unwrap_or_default();
                    let by_cure: HashSet<&String> = self.plan.cures.iter().filter(|c| c.file == f && c.import.as_deref() == Some(b)).flat_map(|c| &c.with).collect();
                    on.iter().copied().filter(|&i| imports(i, &f, b) || by_cure.contains(&run.edits[i].label())).collect::<Vec<_>>()
                }).collect();
                all.sort();
                all.dedup();
                all
            }).collect();
            brought.sort_by_key(Vec::len);
            let edits = if w[0] == "twice" {
                // one of the modules may stay in sight
                if w[8].is_empty() && brought.len() > 1 { brought.pop(); }
                brought.concat()
            } else {
                // what became of this very name; the import that brings the other one; the `open` line; what wrote the word
                let opens = || here(on.clone()).into_iter().filter(|&i| run.edits[i].also.iter().any(|p| p.file == file && p.start == p.end && p.put.trim_start().starts_with("open ")
                    && p.put.split_whitespace().skip(1).any(|s| w[6].split(',').any(|g| g != w[5] && g.contains(s))))).collect::<Vec<_>>();
                let mut v = if w[9].is_empty() { vec![] } else { here(removed(w[9])) };
                if v.is_empty() { v = brought.concat() }
                if v.is_empty() { v = opens() }
                if v.is_empty() && w[9].is_empty() { v = here(named(w[5], false)) }
                if v.is_empty() && w[9].is_empty() { v = removed(w[5]) }
                if v.is_empty() { v = removed(w[9]) }
                v
            };
            let mut edits = edits;
            edits.sort();
            edits.dedup();
            let mut near = vec![];
            if edits.is_empty() {
                // by its line in the new text: near enough to say which edit is next to it
                let old = old(&file)?;
                let at = old.split_inclusive('\n').take(line - 1).map(str::len).sum::<usize>();
                near = here(on.clone());
                near.sort_by_key(|&i| place(i, &file).iter().map(|p| p.abs_diff(at)).min());
            }
            rows.push(Found { kind: w[0].into(), file, line, column: w[3].parse()?, text: w[4].into(), want: w[5].into(), got: w[6].into(), cure: w[7].into(), edits, near });
        }
        Ok(rows)
    }

    /// STATE/names.tsv: for each merge whether its names resolve, and if not, why. With `cure` also writes the cures; what is left goes from the plan.
    pub(crate) fn settle_names(&mut self, run: &mut Run, without: &[usize], cure: bool, hold: bool, old: impl Fn(&str) -> Res<String> + Copy + Sync) -> Res {
        let mut state = BTreeMap::<String, String>::new();
        for i in run.active(without) { state.insert(run.edits[i].label(), "resolves\t0\t".into()); }
        let (mut tries, mut since) = (HashMap::<String, usize>::new(), 0);
        for round in 0.. {
            let texts = self.after(run, without, old)?.0;
            let mut found = self.ask_names(run, without, &texts, old)?;
            // no cause found: the nearest edit, then two, then four
            let mut asked = BTreeSet::new();
            for f in found.iter_mut().filter(|f| !f.near.is_empty()) {
                f.edits = f.near.iter().copied().take(1 << tries.get(&f.file).copied().unwrap_or(0).min(20)).collect();
                asked.insert(f.file.clone());
            }
            let nobody = found.iter().filter(|f| f.edits.is_empty()).count();
            if nobody > 0 { say(format!("{nobody} findings in files that no edit changes: {}", found.iter().find(|f| f.edits.is_empty()).map_or(String::new(), |f| format!("{} `{}` {} in {}:{}", f.kind, f.text, f.want, f.file, f.line)))) }
            let mut why = BTreeMap::<usize, (usize, String)>::new();
            for f in &found {
                for &i in &f.edits {
                    why.entry(i).or_insert_with(|| (0, format!("{}: `{}` in {}:{}, meant {}, found {}; {}{}", f.kind, f.text, f.file, f.line, f.want, f.got, f.cure, if f.near.is_empty() { "" } else { "; cause not found, this edit stands nearest" }))).0 += 1;
                }
            }
            if round == 0 {
                why.iter().for_each(|(i, w)| _ = state.insert(run.edits[*i].label(), format!("{}\t{}\t{}", if cure { "cured" } else { "not" }, w.0, w.1)));
                say(format!("{} findings; the names of {} of {} edits do not resolve", found.len(), why.len(), state.len()));
            }
            if !cure { break }
            let (first, modules) = (self.plan.cures.len() + self.plan.unknown.len(), self.plan.merges.values().map(|m| m.module.clone()).collect::<HashSet<_>>());
            let next = self.plan.cures.iter().map(|c| c.round + 1).max().unwrap_or(0);
            let mut left = BTreeSet::new();
            for f in &found {
                let with: Vec<String> = if f.near.is_empty() { &f.edits } else { &f.near }.iter().map(|&i| run.edits[i].label()).collect();
                let text = texts.get(&f.file).map_or_else(|| old(&f.file), |t| Ok(t.clone()))?;
                let lines: Vec<&str> = text.split('\n').collect();
                let line = lines.get(f.line - 1).copied().unwrap_or("");
                let import = f.cure.strip_prefix("import ").and_then(|c| c.split(' ').next()).map(String::from);
                let mut new = f.cure.split_once("write ").map(|x| (f.text.clone(), x.1.to_string()));
                if f.kind == "level list" { new = Some((String::new(), ".".into())) }
                if new.is_none() && import.is_some() { new = Some((String::new(), String::new())) }
                if f.kind == "open" && !with.is_empty() {
                    let u = Unknown { file: f.file.clone(), name: f.want.clone(), with: with.clone() };
                    if !self.plan.unknown.iter().any(|x| x.file == u.file && x.name == u.name && x.with == u.with) { self.plan.unknown.push(u); continue }
                }
                let nth = lines[..f.line - 1].iter().filter(|l| **l == line).count();
                if self.plan.cures.iter().any(|c| c.round == next && c.file == f.file && c.line == line && c.nth == nth && c.column + 1 == f.column) { continue } // found twice
                let done = self.plan.cures.iter().any(|c| c.round < next && c.file == f.file && new.as_ref().is_some_and(|n| c.new == n.0 && !n.0.is_empty()));
                match new {
                    Some((a, b)) if since < 5 && !done && !with.is_empty() && !f.cure.starts_with("none") && import.as_ref().is_none_or(|m| modules.contains(m)) =>
                        self.plan.cures.push(Cure { file: f.file.clone(), line: line.into(), nth, column: f.column - 1, old: a, new: b, import, with, round: next }),
                    _ => left.extend(f.edits.iter().copied()),
                }
            }
            since += 1;
            if self.plan.cures.len() + self.plan.unknown.len() > first { continue }
            since = 0;
            asked.into_iter().for_each(|f| *tries.entry(f).or_default() += 1);
            if left.is_empty() || !hold { break }
            let mut out: BTreeSet<String> = left.iter().map(|&i| run.edits[i].label()).collect();
            let mut todo: Vec<String> = out.iter().cloned().collect();
            while let Some(l) = todo.pop() {
                todo.extend(run.edits.iter().filter(|e| e.label() == l).flat_map(|e| &e.needs).filter(|n| out.insert((*n).clone())).cloned().collect::<Vec<_>>());
            }
            for (i, e) in run.edits.iter().enumerate().filter(|x| out.contains(&x.1.label())) {
                let text = why.get(&i).filter(|_| left.contains(&i)).map_or("needed by one whose names do not resolve".into(), |w| format!("its names do not resolve: {}", w.1));
                state.insert(e.label(), format!("left out\t{}\t{text}", why.get(&i).map_or(0, |w| w.0)));
                self.plan.held.push(Held { file: e.file.clone(), start: e.start, name: e.id.clone(), why: text });
            }
            run.edits.retain(|e| !out.contains(&e.label()));
            self.plan.merges.retain(|l, _| !out.contains(l));
        }
        let count = |k: &str| state.values().filter(|v| v.starts_with(k)).count();
        say(format!("names: {} resolve, {} cured, {} not, {} left out; {} cures", count("resolves"), count("cured"), count("not"), count("left out"), self.plan.cures.len()));
        auto_general::store::text(format!("{}/names.tsv", self.tree.state), "file\tedit\tnames\tplaces\twhy\n".to_string() + &state.iter().map(|(l, v)| format!("{l}\t{v}\n")).collect::<String>())
    }
}
