//! No row may vanish: every row that a run was given ends as done, put back, left alone or not fitting, the last three with a cause. The rows are read here
//! once more, on their own, before anything is chosen; what became of them is taken from the edits at the end. That both are the same rows, each once, is said
//! by a program made from its proof (rows/Rows.lean). STATE/rows.in: the rows; STATE/record/KIND.rows.tsv: fate, cause, row.
use crate::{cause, closing::Only, direct::{Held, Plan}, kinds::Kind, listed, text::public, tree::{Direct, Tree}};
use auto_general::{Res, edit::Edit, rounds::Run, store};
use serde::{Deserialize, Serialize};
use std::{collections::{BTreeMap, BTreeSet, HashMap, HashSet, hash_map::DefaultHasher}, fs, hash::{Hash, Hasher}, process::Command};

pub const UNFIT: &str = "does not fit";
const ALONE: &str = "left alone";
const OPEN: &str = "only planned, or the run has not ended";

#[derive(Serialize, Deserialize)]
pub struct Asked {
    file: String,
    name: String,
    /// Known before anything is tried: fate and cause.
    fate: Option<(String, String)>,
}

fn sum(text: &[u8]) -> String {
    let mut h = DefaultHasher::new();
    text.hash(&mut h);
    format!("{:016x}", h.finish())
}

/// `auto stamp LIST FOLDER`: beside the list, in LIST.sums, the sum of each file that it speaks of, as the text in FOLDER has it now.
pub fn stamp(list: &str, folder: &str) -> Res {
    let table = fs::read_to_string(list)?;
    let files: BTreeSet<&str> = listed::rows(&table, list)?.iter().map(|r| r.file).collect();
    let out = files.iter().map(|f| Ok(format!("{f}\t{}\n", sum(&fs::read(format!("{folder}/{f}")).map_err(|e| format!("{f}: {e}"))?)))).collect::<Res<String>>()?;
    auto_general::store::text(format!("{list}.sums"), out)?;
    println!("{} files", files.len());
    Ok(())
}

/// The files of the tree that are not as they were when the list was made; none if the list does not say.
pub fn changed(tree: &Tree, list: &str) -> Res<HashSet<String>> {
    let path = format!("{list}.sums");
    if !fs::exists(&path)? {
        eprintln!("{list} does not say from what text it was made (`auto stamp`): only the names are compared");
        return Ok(HashSet::new());
    }
    let table = fs::read_to_string(&path)?;
    let sums: HashMap<&str, &str> = table.lines().map(|l| l.split_once('\t').ok_or(format!("{path}: {l}"))).collect::<Result<_, _>>()?;
    let mut out = HashSet::new();
    for f in tree.modules().into_values() {
        if sums.get(f.as_str()).is_some_and(|s| *s != sum(tree.read(&f).unwrap_or_default().as_bytes())) {
            out.insert(f);
        }
    }
    Ok(out)
}

/// The rows of the table that the run takes its finds from; None: it finds them itself.
fn given(tree: &Tree, d: &Direct, kind: Kind, inside: &BTreeSet<String>) -> Res<Option<Vec<Asked>>> {
    let there: BTreeSet<String> = tree.modules().into_values().collect();
    let row = |file: &str, name: &str, fate: Option<(&str, &str)>| Asked { file: file.into(), name: name.into(), fate: fate.map(|f| (f.0.into(), f.1.into())) };
    if let (Kind::Drop, Some(path)) = (kind, &d.list) {
        let (table, only, changed) = (fs::read_to_string(path)?, Only::read(d)?, changed(tree, path)?);
        let (mut out, mut seen) = (vec![], HashSet::new());
        for r in listed::rows(&table, path)?.iter().filter(|r| d.statuses.iter().any(|s| s == r.status) && only.has(r.file, &r.name)) {
            seen.insert((r.file.to_string(), r.name.to_string()));
            let fate = if !d.within(r.file) { Some((ALONE, "not in the folders of this run")) }
                else if !inside.is_empty() && !inside.contains(r.file) { Some((ALONE, "its file was not asked for")) }
                else if changed.contains(r.file) { Some((UNFIT, "its file has changed since the list was made")) }
                else if there.contains(r.file) && fs::exists(format!("{}/{}", d.whole, r.file))? { None }
                else if !there.contains(r.file) && fs::exists(format!("{}/{}", d.whole, r.file))? { Some((ALONE, "its file is not in the tree of this run")) }
                else { Some((UNFIT, "there is no such file")) };
            out.push(row(r.file, &r.name, fate));
        }
        out.extend(only.one.iter().filter(|x| !seen.contains(*x)).map(|(f, n)| row(f, n, Some((UNFIT, "asked for, but the list has no such row with a status that goes")))));
        return Ok(Some(out));
    }
    let (Kind::Dedup, Some(path)) = (kind, d.equal.as_ref().or(d.order.as_ref())) else { return Ok(None) };
    let (table, facts, modules) = (fs::read_to_string(path)?, tree.facts()?, tree.modules());
    let own: HashSet<(&str, &str)> = facts.iter().flat_map(|(m, fs)| fs.iter().map(|f| (modules[m].as_str(), public(&f.n)))).collect();
    let mut rows = BTreeSet::<(&str, &str)>::new(); // `order.tsv` has one in several groups
    for l in table.lines().skip(d.equal.is_some() as usize) {
        let w: Vec<&str> = l.split('\t').collect();
        if d.equal.is_some() {
            rows.insert((w.get(4).ok_or(format!("{path}: {l}"))?, public(w.get(11).ok_or(format!("{path}: {l}"))?)));
        } else {
            for m in w.iter().skip(2) {
                let (f, rest) = m.split_once(':').ok_or(format!("{path}: {l}"))?;
                rows.insert((f, public(rest.split_once(':').ok_or(format!("{path}: {l}"))?.1)));
            }
        }
    }
    Ok(Some(rows.into_iter().map(|(f, n)| row(f, n, if !d.here(f) { Some((ALONE, "not in the folders of this run")) }
        else if !inside.is_empty() && !inside.contains(f) { Some((ALONE, "its file was not asked for")) }
        else if !there.contains(f) { if fs::exists(format!("{}/{f}", d.whole)).unwrap_or(false) { Some((ALONE, "its file is not in the tree of this run")) } else { Some((UNFIT, "there is no such file")) } }
        else if !own.contains(&(f, n)) { Some((UNFIT, "the text has no such declaration")) } else { None })).collect()))
}

/// Before the run: writes the rows down. Stops if one has no answer, or (without `"unfit": "go on"` in config.json) does not fit.
pub fn begin(tree: &Tree, d: &Direct, kind: Kind, inside: &BTreeSet<String>, edits: &[Edit], held: &[Held]) -> Res {
    let asked = given(tree, d, kind, inside)?.unwrap_or_else(|| edits.iter().map(|e| (&e.file, &e.id)).chain(held.iter().map(|h| (&h.file, &h.name)))
        .collect::<BTreeSet<_>>().into_iter().map(|(f, n)| Asked { file: f.clone(), name: n.clone(), fate: None }).collect());
    auto_general::store::text(format!("{}/rows.in", tree.state), asked.iter().map(|a| format!("{}\t{}\n", a.file, a.name)).collect::<String>())?;
    store::write(&format!("{}/rows.json", tree.state), &asked)?;
    // `done` is said at the end only: a run that is refused or stopped has done nothing yet
    let table: Vec<String> = table(tree, d, kind, edits, held)?.into_iter().map(|l| l.strip_prefix("done\t\t").map_or(l.clone(), |r| format!("{ALONE}\t{OPEN}\t{r}"))).collect();
    let (unfit, _) = write(tree, kind, &table)?;
    auto_general::say(format!("{} rows, {unfit} of them do not fit, {} to be tried", table.len(), table.iter().filter(|l| l.split('\t').nth(1) == Some(OPEN)).count()));
    if unfit > 0 && d.unfit.as_deref() != Some("go on") {
        return Err(format!("{unfit} rows do not fit the text, see record/{}.rows.tsv; nothing was changed. `\"unfit\": \"go on\"` in config.json goes on without them", kind.name()).into());
    }
    Ok(())
}

pub fn end(tree: &Tree, d: &Direct, kind: Kind, run: &Run, plan: &Plan) -> Res {
    if fs::exists(format!("{}/rows.json", tree.state))? {
        let said = write(tree, kind, &table(tree, d, kind, &run.edits, &plan.held)?)?.1;
        auto_general::say(format!("rows: {said}"));
    }
    Ok(())
}

fn table(tree: &Tree, d: &Direct, kind: Kind, edits: &[Edit], held: &[Held]) -> Res<Vec<String>> {
    let asked: Vec<Asked> = store::read(&format!("{}/rows.json", tree.state))?;
    let (listed, table) = (kind == Kind::Drop && d.list.is_some(), kind == Kind::Dedup && (d.equal.is_some() || d.order.is_some()));
    let messages = cause::messages(&tree.state, kind.name());
    let mut fate = BTreeMap::<(&str, &str), (&str, String)>::new();
    // what an edit takes away stands before the arrow; what it cites stays
    let keys = |id: &'_ str| -> Vec<String> { if table { id.split([' ', '\u{0}']).take_while(|w| !matches!(*w, "->" | ":=")).map(|w| public(w).to_string()).collect() } else { vec![id.into()] } };
    let ids: Vec<(Vec<String>, &str, (&str, String))> = held.iter().map(|h| (keys(&h.name), h.file.as_str(), (ALONE, h.why.clone())))
        .chain(edits.iter().map(|e| (keys(&e.id), e.file.as_str(), match e.taken_back {
            None if e.lost => (ALONE, "a part of it was not done: another change stands at its place".into()),
            None => ("done", String::new()),
            Some(c) => ("put back", messages.get(&(e.file.clone(), e.id.clone())).cloned().unwrap_or_else(|| format!("{c:?}"))),
        }))).collect();
    for (names, file, f) in &ids {
        names.iter().for_each(|n| _ = fate.insert((file, n), f.clone())); // an edit has the last word
    }
    let one = |s: &str| s.split_whitespace().collect::<Vec<_>>().join(" ");
    let line = |f: &str, why: &str, file: &str, name: &str| format!("{f}\t{}\t{file}\t{name}", if f == "done" { String::new() } else if why.trim().is_empty() { "no cause was written down".into() } else { one(why) });
    let mut out = vec![];
    for a in &asked {
        match (fate.get(&(a.file.as_str(), a.name.as_str())), &a.fate) {
            (Some((_, why)), _) if why == listed::MOVED => out.push(line(UNFIT, why, &a.file, &a.name)),
            (Some((f, why)), _) => out.push(line(f, why, &a.file, &a.name)),
            (None, Some((f, why))) => out.push(line(f, why, &a.file, &a.name)),
            (None, None) if table => out.push(line(ALONE, "it is the one that stays, stands alone here, or nobody uses it (`drop` decides)", &a.file, &a.name)),
            (None, None) => {} // the check finds it
        }
    }
    if listed {
        // nothing is made up either
        let given: HashSet<(&str, &str)> = asked.iter().map(|a| (a.file.as_str(), a.name.as_str())).collect();
        out.extend(edits.iter().filter(|e| !given.contains(&(e.file.as_str(), e.id.as_str()))).map(|e| line("done", "", &e.file, &e.id)));
    }
    Ok(out)
}

/// Writes the table and has it checked: how many do not fit, and the numbers.
fn write(tree: &Tree, kind: Kind, table: &[String]) -> Res<(usize, String)> {
    let (rows, to) = (format!("{}/rows.in", tree.state), format!("{}/record/{}.rows.tsv", tree.state, kind.name()));
    fs::create_dir_all(format!("{}/record", tree.state))?;
    auto_general::store::text(&to, table.iter().map(|l| format!("{l}\n")).collect::<String>())?;
    let program = concat!(env!("CARGO_MANIFEST_DIR"), "/../rows/check");
    let said = Command::new(program).args([&rows, &to]).output().map_err(|e| format!("{program} (rows/build.sh makes it): {e}"))?;
    let text = String::from_utf8_lossy(&said.stdout).trim().to_string();
    if !said.status.success() {
        let (given, there) = (fs::read_to_string(&rows)?, table.iter().filter_map(|l| l.splitn(3, '\t').nth(2)).collect::<HashSet<_>>());
        let lost: Vec<&str> = given.lines().filter(|l| !there.contains(l)).collect();
        return Err(format!("ROWS LOST: {text}; {} without a fate: {}", lost.len(), lost.iter().take(5).copied().collect::<Vec<_>>().join("; ")).into());
    }
    Ok((table.iter().filter(|l| l.starts_with(UNFIT)).count(), text))
}
