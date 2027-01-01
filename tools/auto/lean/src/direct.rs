//! A run on a block of a large repository (config: `direct`): compiled by a program of its own, no git, no costs. The texts
//! before the run are kept in STATE/before/, so a killed run goes on from STATE/run.json; the outcome of every edit is a row in
//! STATE/record/KIND.tsv.
use crate::{meanings, near,
    assume::{self, assume},
    blocks::Blocks,
    cause,
    job::{Face, Meaning, Order, face, face_name, generated, meaning, says_it},
    hollow,
    kinds::{Kind, Left, drop_unused},
    merge::{Found, Merge, code_lines, dedup, link, missing, one_open, with_imports},
    listed::{self, Imports},
    loadorder::{self, Loads},
    opens::{self, Bits, Keys, Spaces, Unknown},
    outside::{Whole, in_parts},
    text::*,
    tree::{Direct, Tree, tail},
    weaken::weaken,
};
use auto_general::{
    watch,
    Res,
    edit::{Edit, Place, apply},
    record::Record,
    rounds::{Answer, Blame, Finding, Message, Project, Rounds, Run, Scope},
    say,
    settings::Cause,
    store,
};
use serde::{Deserialize, Serialize};
use std::{
    collections::{BTreeMap, BTreeSet, HashMap, HashSet},
    sync::OnceLock,
    fs,
    io::{BufRead, BufReader},
    process::{Command, Stdio},
};

/// What became of a file in one call of the builder: the second column of times.tsv.
#[derive(Clone, Copy, PartialEq, Debug)]
pub(crate) enum Compiled {
    Ok,
    /// Against an old compiled file of something it imports.
    Old,
    Error,
    /// Not tried: something it imports failed.
    Needs,
}

impl Compiled {
    fn parse(word: &str) -> Res<Compiled> {
        Ok(match word {
            "ok" => Compiled::Ok,
            "old" => Compiled::Old,
            "error" => Compiled::Error,
            "needs" => Compiled::Needs,
            _ => return Err(format!("times.tsv: unknown outcome {word}").into()),
        })
    }
}

/// A declaration left alone, for the record.
#[derive(Serialize, Deserialize, Clone)]
pub struct Held {
    pub file: String,
    pub start: usize,
    pub name: String,
    pub why: String,
}

/// The plan of a pass, beside run.json.
#[derive(Serialize, Deserialize)]
pub(crate) struct Plan {
    pub(crate) held: Vec<Held>,
    /// Last parts of the names of all opened namespaces: their lines stay.
    opened: BTreeSet<String>,
    face: Face,
    #[serde(default)]
    meaning: Meaning,
    /// Files to compile (with all they import); empty: every file.
    only: BTreeSet<String>,
    #[serde(default)]
    files: listed::Files,
    /// Of `dedup`, by the label of the edit.
    #[serde(default)]
    pub(crate) merges: BTreeMap<String, Merge>,
    /// Module -> what it imports in the untouched text.
    #[serde(default)]
    pub(crate) imports: BTreeMap<String, Vec<String>>,
    /// Names in `open` commands that the text did not show to be gone; Lean said so.
    #[serde(default)]
    pub(crate) unknown: Vec<Unknown>,
    /// Names that leave the `open` commands of a file as long as one of `with` is active: the new import gives a short name a second meaning.
    #[serde(default)]
    pub(crate) closed: Vec<Unknown>,
    /// (file, name): that did not help.
    #[serde(default)]
    pub(crate) refused: BTreeSet<(String, String)>,
    /// Full names where a short one does not mean the same any more (names.rs).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub(crate) cures: Vec<crate::names::Cure>,
    /// They are looked for again before each compile.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    cure: bool,
}

/// A whole pass of the builder that goes on while a failure is looked into.
pub(crate) struct Pass {
    child: std::process::Child,
    /// In a lock only because other threads read the rest of `Work`.
    news: std::sync::Mutex<std::sync::mpsc::Receiver<(String, bool)>>,
    reader: Option<std::thread::JoinHandle<String>>,
    /// What the texts were made from, and whether everything is compiled.
    key: (u64, bool),
    start: std::time::Instant,
    /// Seconds until the first file was through.
    ready: Option<f64>,
    /// Length of times.tsv before.
    done: usize,
}

impl Drop for Pass {
    /// Its compiles end with it (setpriv, bwrap --die-with-parent).
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

enum Heard {
    Failed(Answer),
    Ended(BTreeMap<String, Compiled>, String),
    /// Something was taken back, and it is time to begin again with that.
    Again,
}

pub(crate) struct Work<'a> {
    pub(crate) pass: Option<Pass>,
    /// Errors of the last private try, by file; processor and waiting seconds since `took`.
    pub(crate) said: HashMap<String, Vec<Message>>,
    pub(crate) spent: (f64, f64),
    pub(crate) tree: &'a Tree,
    pub(crate) direct: &'a Direct,
    kind: Kind,
    pub(crate) plan: Plan,
    /// The imports before the run, and every file. With a list files that become empty are deleted, so the tree does not tell any more.
    pub(crate) old: Imports,
    pub(crate) all: BTreeMap<String, String>,
    /// Files that are known to fail: no build stops for them.
    aside: Vec<String>,
    spaces: OnceLock<Spaces>,
    /// The order in which the untouched files are loaded.
    loads: OnceLock<Loads>,
    /// Module -> the names that its untouched text declares (meanings.rs).
    pub(crate) names: OnceLock<HashMap<String, HashSet<String>>>,
}

/// The names that left a scope command though something they can mean stands (opens.rs, `lost_but_there`): file, line without what is deleted, name.
/// `now`: the text of a file (module, file) that is not as before, empty if it is gone.
fn scopes(d: &Direct, plan: &Plan, imports: &Imports, all: &BTreeMap<String, String>, on: &[&Edit], old: impl Fn(&str) -> Result<String, String> + Sync, now: impl Fn(&str, &str) -> Option<String> + Sync) -> Res<Vec<String>> {
    let labels: HashSet<String> = on.iter().map(|e| e.label()).collect();
    let texts: Vec<(&String, &String, String)> = all.iter().filter_map(|(m, f)| Some((m, f, now(m, f)?))).filter(|x| !x.2.is_empty()).collect();
    let mut own = HashMap::<&str, Vec<&Edit>>::new();
    on.iter().for_each(|e| own.entry(&e.file).or_default().push(e));
    let changed = crate::outside::in_parts(&texts, |(m, f, new)| {
        let mut left = old(f)?;
        for e in own.get(f.as_str()).into_iter().flatten() {
            let space: String = left[e.start..e.end].bytes().map(|b| if b == b'\n' { '\n' } else { ' ' }).collect();
            left.replace_range(e.start..e.end, &space);
        }
        if own.contains_key(f.as_str()) {
            left = without_hollow(&left, &plan.opened);
        }
        let free = plan.unknown.iter().filter(|u| u.with.iter().all(|e| labels.contains(e))).chain(plan.closed.iter().filter(|u| u.with.iter().any(|e| labels.contains(e))));
        Ok(opens::Changed { module: m, left, new: new.clone(), free: free.filter(|u| u.file == **f).map(|u| u.name.as_str()).collect() })
    })?;
    let bad = opens::lost_but_there(d, imports, &changed, |m| { let f = &all[m]; now(m, f).map_or_else(|| old(f), Ok) })?;
    Ok(bad.into_iter().map(|(m, line, name)| format!("{}:{line}: {name}", all[&m])).collect())
}

/// `auto scopes STATE`: that check on the text of the last run in this folder as it stands in the tree.
pub fn check_scopes(tree: &Tree) -> Res {
    let last = || fs::read_dir(&tree.state).ok()?.flatten().map(|e| e.path().to_string_lossy().into_owned()).filter(|p| p.contains("/done-")).max();
    let path = format!("{}/run.json", tree.state);
    let run: Run = store::read(&if fs::exists(&path)? { path } else { last().ok_or("no run in this folder")? })?;
    let plan: Plan = store::read(&format!("{}/run-plan.json", tree.state))?;
    let before = |f: &str| fs::read_to_string(format!("{}/before/{f}", tree.state)).map_err(|e| format!("before/{f}: {e}"));
    let mut all: BTreeMap<String, String> = tree.modules();
    // files that went whole: `before` has them still
    plan.imports.keys().filter(|m| !all.contains_key(*m)).map(|m| (m.clone(), m.replace('.', "/") + ".lean")).collect::<Vec<_>>().into_iter().for_each(|(m, f)| _ = all.insert(m, f));
    let on: Vec<&Edit> = run.active(&[]).into_iter().map(|i| &run.edits[i]).collect();
    let bad = scopes(direct(tree)?, &plan, &plan.imports.clone().into_iter().collect(), &all, &on, before, |_, f| { let new = tree.read(f).unwrap_or_default(); (before(f).ok()? != new).then_some(new) })?;
    bad.iter().for_each(|b| println!("{b}"));
    println!("{} names left their commands though what they mean stays", bad.len());
    if bad.is_empty() { Ok(()) } else { Err("the text is not right".into()) }
}

fn files(e: &Edit) -> impl Iterator<Item = &String> {
    std::iter::once(&e.file).chain(e.also.iter().map(|p| &p.file))
}

impl Work<'_> {
    /// The active edits that stand in `file` or in what it depends on.
    pub(crate) fn near(&self, run: &Run, file: &str) -> Res<BTreeSet<usize>> {
        let mut at = self.above(file)?;
        at.insert(file.into());
        Ok(run.active(&[]).into_iter().filter(|&i| !self.touches(&run.edits[i]).is_disjoint(&at)).collect())
    }

    pub(crate) fn before(&self, file: &str) -> Res<String> {
        let path = format!("{}/before/{file}", self.tree.state);
        fs::read_to_string(&path).map_err(|e| format!("{path}: {e}").into())
    }

    /// The files with an edited place, as they are with the active edits. `old`: reads the untouched text.
    fn texts(&self, run: &mut Run, without: &[usize], within: Option<&BTreeSet<String>>, old: impl Fn(&str) -> Res<String>) -> Res<BTreeMap<String, String>> {
        run.edits.iter_mut().for_each(|e| e.lost &= within.is_some());
        let mut on = BTreeMap::<String, Vec<usize>>::new();
        self.plan.merges.values().flat_map(|m| &m.users).for_each(|u| _ = on.entry(u.0.clone()).or_default());
        let mut asked = link(&self.plan.merges, run, without);
        for e in &run.edits {
            files(e).for_each(|f| _ = on.entry(f.clone()).or_default());
        }
        for i in run.active(without) {
            files(&run.edits[i]).for_each(|f| on.entry(f.clone()).or_default().push(i));
        }
        on.retain(|f, _| within.is_none_or(|w| w.contains(f)));
        let module: HashMap<String, String> = if asked.is_empty() { HashMap::new() } else { self.tree.modules().into_iter().map(|(m, f)| (f, m)).collect() };
        let mut out = BTreeMap::new();
        for (file, mut mine) in on {
            mine.dedup();
            let mut new = apply(&file, &old(&file)?, &mut run.edits, &mine);
            if !mine.is_empty() {
                new = without_hollow(&new, &self.plan.opened).trim_end_matches('\n').to_string() + "\n";
            }
            if let Some(mut more) = asked.remove(&file) {
                more.retain(|m| !self.plan.imports[&module[&file]].contains(m));
                let (text, lines) = with_imports(&one_open(&new), &missing(&self.plan.imports, &module[&file], more));
                new = text;
                run.edits.iter_mut().filter(|e| e.file == file).for_each(|e| e.now += lines);
            }
            out.insert(file, new);
        }
        Ok(out)
    }

    /// Every file that is not as before with the active edits, and with a list the modules that go whole (their texts are what is left of them).
    pub(crate) fn after(&self, run: &mut Run, without: &[usize], old: impl Fn(&str) -> Res<String> + Copy + Sync) -> Res<(BTreeMap<String, String>, HashSet<String>)> {
        self.after_in(run, without, None, old)
    }

    /// `within`: only these files; all that they import must be among them.
    pub(crate) fn after_in(&self, run: &mut Run, without: &[usize], within: Option<&BTreeSet<String>>, old: impl Fn(&str) -> Res<String> + Copy + Sync) -> Res<(BTreeMap<String, String>, HashSet<String>)> {
        let mut texts = self.texts(run, without, within, old)?;
        let mut gone = HashSet::new();
        if self.direct.list.is_some() {
            for file in self.plan.files.needless.iter().filter_map(|m| self.all.get(m)).filter(|f| within.is_none_or(|w| w.contains(*f)) && !texts.contains_key(*f)).collect::<Vec<_>>() {
                texts.insert(file.clone(), old(file)?);
            }
            let away = self.direct.away()?;
            for file in self.all.values().filter(|f| away.contains(*f) && within.is_none_or(|w| w.contains(*f)) && !texts.contains_key(*f)).cloned().collect::<Vec<_>>() {
                let text = old(&file)?;
                texts.insert(file, text);
            }
            gone = self.all.iter().filter(|(_, f)| !self.plan.files.stay.contains(*f) && texts.get(*f).is_some_and(|t| hollow::empty(t) || away.contains(*f) && !hollow::declares(t))).map(|x| x.0.clone()).collect();
            for (_, file) in self.all.iter().filter(|x| within.is_none_or(|w| w.contains(x.1))).filter(|x| !gone.contains(x.0) && self.old[x.0].iter().any(|i| gone.contains(i))) {
                let text = texts.remove(file).map_or_else(|| old(file), Ok)?;
                texts.insert(file.clone(), loadorder::without_gone(&text, &gone, self.loads(old)?, |m| Ok(loadorder::header(&old(&self.all[m])?).1))?);
            }
        }
        self.unopen(run, without, &mut texts, &gone, within, old)?;
        Ok((texts, gone))
    }

    fn loads(&self, old: impl Fn(&str) -> Res<String>) -> Res<&Loads> {
        if self.loads.get().is_none() {
            let _ = self.loads.set(Loads::read(self.all.keys(), |m| old(&self.all[m]), &loadorder::sources(&self.direct.packages, &self.direct.lean))?);
        }
        self.loads.get().ok_or_else(|| "no order".into())
    }

    /// The files that load the others in another order than before, in STATE/order.tsv: they can mean something else though nobody edited them.
    fn reordered(&self, texts: &BTreeMap<String, String>, gone: &HashSet<String>, old: impl Fn(&str) -> Res<String>) -> Res<BTreeSet<String>> {
        let new = self.all.iter().filter(|x| !gone.contains(x.0)).filter_map(|(m, f)| Some((m.as_str(), texts.get(f)?.as_str())));
        let before = self.loads(old)?;
        let found = loadorder::changed(before, &before.with(new, gone));
        auto_general::store::text(format!("{}/order.tsv", self.tree.state), found.iter().map(|(m, why)| format!("{}\t{why}\n", self.all[m])).collect::<String>())?;
        say(match found.iter().next() {
            None => "every file loads the others in the order of before".into(),
            Some((m, why)) => format!("{} files load the others in another order (order.tsv), for example {}: {why}", found.len(), self.all[m]),
        });
        Ok(found.keys().map(|m| self.all[m].clone()).collect())
    }

    /// Takes the names of namespaces that are gone out of the `open` commands, in every file that sees them.
    fn unopen(&self, run: &Run, without: &[usize], texts: &mut BTreeMap<String, String>, gone: &HashSet<String>, within: Option<&BTreeSet<String>>, old: impl Fn(&str) -> Res<String> + Sync) -> Res {
        if self.spaces.get().is_none() {
            let _ = self.spaces.set(Spaces::read(self.direct, &self.all, &self.plan.files.light, &old)?);
        }
        let spaces = self.spaces.get().ok_or("no spaces")?;
        let on: HashSet<String> = run.active(without).into_iter().map(|i| run.edits[i].label()).collect();
        let unknown: Vec<&Unknown> = self.plan.unknown.iter().filter(|u| u.with.iter().all(|e| on.contains(e))).collect();
        let here = |f: &String| within.is_none_or(|w| w.contains(f));
        let lost = spaces.lost(&self.old, |m| here(&self.all[m]), |m| if gone.contains(m) { Some("") } else { texts.get(&self.all[m]).map(String::as_str) })?;
        let names: HashMap<&String, Vec<&str>> = unknown.iter().fold(HashMap::new(), |mut all, u| { all.entry(&u.file).or_insert_with(Vec::new).push(&u.name); all });
        for (m, file) in self.all.iter().filter(|x| here(x.1) && !gone.contains(x.0) && (lost.contains_key(x.0) || names.contains_key(x.1))) {
            let text = texts.get(file).map_or_else(|| old(file), |t| Ok(t.clone()))?;
            let dead = |at: usize, n: &str| lost.get(m).is_some_and(|l| l.contains(&(at, n.to_string()))) || names.get(file).is_some_and(|u| u.contains(&opens::bare(n)));
            if let Some(new) = opens::without(&text, dead) {
                texts.insert(file.clone(), new);
            }
        }
        for c in self.plan.closed.iter().filter(|c| here(&c.file) && c.with.iter().any(|e| on.contains(e))) {
            let text = texts.remove(&c.file).map_or_else(|| old(&c.file), Ok)?;
            let new = opens::closed(&text, &c.name).unwrap_or(text);
            texts.insert(c.file.clone(), new);
        }
        self.cured(&on, texts, within, old)
    }

    /// The first look at all edits together: the files that change, those that go. With a list also the `open` commands of files that are not in the
    /// tree: a hollow `namespace X` stays for these; what cannot be helped that way is told (file, name).
    fn first(&mut self, run: &mut Run, old: impl Fn(&str) -> Res<String> + Copy + Sync) -> Res<(BTreeMap<String, String>, HashSet<String>, Vec<(String, String)>)> {
        self.plan.files.needless.clear();
        let (mut texts, mut gone) = self.after(run, &[], old)?;
        if self.direct.list.is_none() {
            return Ok((texts, gone, vec![]));
        }
        let whole = Whole::read(self.direct)?;
        self.needless(&whole, &gone, old)?;
        if !self.plan.files.needless.is_empty() {
            (texts, gone) = self.after(run, &[], old)?;
        }
        // an import that changes nothing is left out, so a file can have fewer users than `needless` counts
        loop {
            let more: Vec<String> = self.standing(&texts, &gone, old)?.into_iter().filter(|x| x.1.starts_with("LEFT")).filter_map(|x| self.plan.files.design.iter().find(|m| self.all[*m] == x.0).cloned()).collect();
            if more.is_empty() { break }
            self.plan.files.needless.extend(more);
            (texts, gone) = self.after(run, &[], old)?;
        }
        let mut far = self.outsiders(&whole, &texts, &gone, old)?;
        if !far.is_empty() {
            self.plan.opened = far.iter().filter_map(|x| x.1.rsplit('.').next()).map(String::from).collect();
            (texts, gone) = self.after(run, &[], old)?;
            far = self.outsiders(&whole, &texts, &gone, old)?;
        }
        far.iter().for_each(|(f, n)| say(format!("not in the tree, but it opens what goes: {f}: {n}")));
        Ok((texts, gone, far))
    }

    /// Looks for the files that declared nothing before the run, and for those of them that go with `gone`.
    fn needless(&mut self, whole: &Whole, gone: &HashSet<String>, old: impl Fn(&str) -> Res<String> + Sync) -> Res {
        let roots = hollow::roots(&whole.top);
        let there: HashSet<&str> = self.all.values().map(String::as_str).filter(|f| !self.plan.files.light.contains(*f)).collect();
        let outside = |f: &str| whole.index.get(f).is_none_or(|&i| whole.users[i].iter().any(|&u| !there.contains(whole.files[u].as_str())));
        let all: Vec<(&String, &String)> = self.all.iter().collect();
        let found = crate::outside::in_parts(&all, |(m, f)| Ok((hollow::empty(&old(f).map_err(|e| e.to_string())?), m.to_string(), roots.contains(*m) || outside(f))))?;
        self.plan.files.design = found.iter().filter(|x| x.0).map(|x| x.1.clone()).collect();
        self.plan.files.stay.extend(found.iter().filter(|x| x.0 && x.2).map(|x| self.all[&x.1].clone()));
        let free = found.into_iter().filter(|x| x.0 && !x.2).map(|x| x.1).collect();
        self.plan.files.needless = hollow::needless(&free, gone, &self.old);
        Ok(())
    }

    /// The files that stay though they declare nothing, each with its reason.
    fn standing(&self, texts: &BTreeMap<String, String>, gone: &HashSet<String>, old: impl Fn(&str) -> Res<String>) -> Res<BTreeMap<String, String>> {
        let all: Vec<(&str, &str, String)> = self.all.iter().filter(|x| !gone.contains(x.0)).map(|(m, f)| Ok((m.as_str(), f.as_str(), texts.get(f).map_or_else(|| old(f), |t| Ok(t.clone()))?))).collect::<Res<_>>()?;
        let held = |_: &str, f: &str| self.plan.files.stay.contains(f).then(|| "the lakefile names it, or a file that is not compiled imports it".into());
        Ok(hollow::left(all.iter().map(|x| (x.0, x.1, x.2.as_str())), &self.plan.files.design, held))
    }

    /// Writes them to STATE/hollow.tsv. None may be there without a reason.
    fn left(&self, texts: &BTreeMap<String, String>, gone: &HashSet<String>, old: impl Fn(&str) -> Res<String>) -> Res {
        let found = self.standing(texts, gone, old)?;
        auto_general::store::text(format!("{}/hollow.tsv", self.tree.state), found.iter().map(|(f, why)| format!("{f}\t{why}\n")).collect::<String>())?;
        let bad: Vec<&String> = found.iter().filter(|x| x.1.starts_with("LEFT")).map(|x| x.0).collect();
        say(format!("{} files that declared nothing before go too; {} files declare nothing and stay for a reason (hollow.tsv)", self.plan.files.needless.len(), found.len() - bad.len()));
        if !bad.is_empty() {
            say(format!("LEFT: {} files declare nothing and still stand, for example {}", bad.len(), bad[0]));
        }
        Ok(())
    }

    fn outsiders(&self, whole: &Whole, texts: &BTreeMap<String, String>, gone: &HashSet<String>, old: impl Fn(&str) -> Res<String> + Sync) -> Res<Vec<(String, String)>> {
        let changed: Vec<(&String, &String)> = self.all.iter().filter(|x| texts.contains_key(x.1)).collect();
        let lost: Vec<(usize, Vec<String>)> = in_parts(&changed, |(m, f)| {
            let now = if gone.contains(*m) { HashSet::new() } else { opens::given(&texts[*f]) };
            let at = whole.index.get(*f).copied().ok_or(format!("{f}: not in the whole repository"))?;
            Ok((at, opens::given(&old(f).map_err(|e| e.to_string())?).into_iter().filter(|n| !now.contains(n)).collect()))
        })?;
        let ends: HashSet<String> = lost.iter().flat_map(|x| &x.1).flat_map(|n| opens::ends_of(n)).collect();
        let tree: HashMap<&str, &String> = self.all.iter().map(|(m, f)| (f.as_str(), m)).collect();
        let see: Vec<usize> = whole.above(lost.iter().filter(|x| !x.1.is_empty()).map(|x| x.0)).into_iter().filter(|&i| !tree.contains_key(whole.files[i].as_str())).collect();
        // all that such a file opens: one name may be found in the namespace of another
        let ask = in_parts(&see, |&i| Ok((i, opens::asked(&whole.text(&whole.files[i])?))))?;
        let ask: Vec<_> = ask.into_iter().filter(|x| x.1.iter().any(|w| ends.contains(w))).collect();
        let mut keys = Keys::new(ask.iter().flat_map(|x| &x.1));
        let near: Vec<usize> = whole.below(ask.iter().map(|x| x.0)).into_iter().collect();
        let given = in_parts(&near, |&i| {
            let f = &whole.files[i];
            Ok(match tree.get(f.as_str()) {
                Some(m) if gone.contains(*m) => vec![],
                Some(_) if texts.contains_key(f) => keys.wanted(&texts[f]),
                _ => keys.wanted(&whole.text(f)?),
            })
        })?;
        let mut bits = |names: Vec<String>| { let mut b = Bits::default(); names.into_iter().for_each(|n| b.put(keys.number(n) as usize)); b };
        let gives: HashMap<usize, Bits> = near.iter().copied().zip(given.into_iter().map(&mut bits)).collect();
        let less: HashMap<usize, Bits> = lost.into_iter().filter(|x| gives.contains_key(&x.0)).map(|(i, names)| (i, bits(names))).collect();
        let mut out = vec![];
        for (i, _) in ask {
            let mut now = Bits::default();
            let below = whole.below([i].into_iter());
            below.iter().for_each(|k| now.join(&gives[k]));
            let mut was = now.clone();
            below.iter().filter_map(|k| less.get(k)).for_each(|b| was.join(b));
            let text = whole.text(&whole.files[i])?;
            let left = opens::lost(&text, &text, [&|n| keys.has(&was, n), &|n| keys.some(&was, n)], [&|n| keys.has(&now, n), &|n| keys.some(&now, n)]);
            out.extend(left.into_iter().map(|x| opens::bare(&x.1).to_string()).collect::<BTreeSet<_>>().into_iter().map(|w| (whole.files[i].clone(), w)));
        }
        Ok(out)
    }

    /// Lean does not know a namespace that an `open` names, and something under it was deleted: true if that is new, and one more try is due.
    pub(crate) fn learn(&mut self, run: &Run, without: &[usize], red: &[String]) -> Res<bool> {
        let on: Vec<&Edit> = run.active(without).into_iter().map(|i| &run.edits[i]).collect();
        let before = self.plan.unknown.len();
        for file in red {
            let text = self.tree.read(file)?;
            for e in self.errors(file).iter().filter(|e| e.text.contains("nknown namespace") || opens::at_line(&text, e.line)) {
                let said: Vec<&str> = quoted(&e.text);
                for name in opens::wanted(&text).into_iter().filter(|w| said.iter().any(|q| ends(q, w) || ends(w, q))) {
                    let with: Vec<String> = on.iter().filter(|e| e.names.iter().any(|n| prefixes(n).any(|p| ends(p, &name)))).map(|e| e.label()).collect();
                    if !with.is_empty() && !self.plan.unknown.iter().any(|u| u.file == *file && u.name == name && u.with == with) {
                        say(format!("{file}:{}: `{name}` is not known any more: it leaves the `open`", e.line));
                        self.plan.unknown.push(Unknown { file: file.clone(), name, with });
                    }
                }
            }
        }
        let new = self.plan.unknown.len() > before;
        if new {
            store::write(&format!("{}/run-plan.json", self.tree.state), &self.plan)?;
        }
        Ok(new)
    }

    pub(crate) fn write(&self, run: &mut Run, without: &[usize]) -> Res {
        let (mut texts, gone) = self.after(run, without, |f| self.before(f))?;
        if self.direct.list.is_some() {
            let on: Vec<&Edit> = run.active(without).into_iter().map(|i| &run.edits[i]).collect();
            let bad = scopes(self.direct, &self.plan, &self.old, &self.all, &on, |f| self.before(f).map_err(|e| e.to_string()), |m, f| if gone.contains(m) { Some(String::new()) } else { texts.get(f).cloned() })?;
            if !bad.is_empty() {
                return Err(format!("nothing is written: {} names left their commands though what they mean stays:\n{}", bad.len(), bad.join("\n")).into());
            }
        }
        let mut new = vec![];
        for (m, file) in &self.all {
            if gone.contains(m) {
                texts.remove(file);
                if fs::exists(self.tree.full(file))? { new.push(Ok((self.tree.full(file), None))) }
            } else if !texts.contains_key(file) {
                texts.insert(file.clone(), self.before(file)?); // it may be changed or gone from the round before
            }
        }
        let changed = texts.into_iter().filter(|(f, t)| self.tree.read(f).ok().as_ref() != Some(t));
        store::all(new.into_iter().chain(changed.map(|(f, t)| Ok((self.tree.full(&f), Some(t.into_bytes()))))))
    }

    /// With everything they import, in a file for the builder.
    fn list(&self, wanted: &BTreeSet<String>) -> Res<(String, usize)> {
        let (imports, modules) = (self.tree.imports()?, self.tree.modules());
        let mut todo: Vec<&String> = modules.iter().filter(|x| wanted.is_empty() || wanted.contains(x.1)).map(|x| x.0).collect();
        let mut seen: BTreeSet<&String> = todo.iter().copied().collect();
        while let Some(m) = todo.pop() {
            todo.extend(imports[m].iter().filter(|i| seen.insert(i)));
        }
        let path = format!("{}/compile.txt", self.tree.state);
        auto_general::store::rough(&path, seen.iter().map(|m| format!("{}\n", modules[*m])).collect::<String>())?;
        Ok((path, seen.len()))
    }

    fn build(&self, list: &str, old: &str) -> Res<(BTreeMap<String, Compiled>, String)> {
        self.build_in(&format!("{}/{}", self.tree.config.tree, self.tree.config.src), &self.direct.out, list, old, self.direct.jobs)
    }

    /// One call of the builder: file -> outcome, for the files it looked at; and what it says at the end.
    /// `old`: "1" in a pass (an older compile counts only above what is not in order), "try" in a search about one file (it counts always), "" everything new.
    pub(crate) fn build_in(&self, src: &str, to: &str, list: &str, old: &str, jobs: usize) -> Res<(BTreeMap<String, Compiled>, String)> {
        let (d, times) = (self.direct, format!("{to}/times.tsv"));
        let done = fs::metadata(&times).map_or(0, |m| m.len() as usize);
        // the builder ends with this program, and its compiles with it: a killed run leaves nothing that still writes
        let mut c = Command::new("setpriv");
        c.args(["--pdeathsig", "KILL", "python3", "-I", &d.builder, src, to, list, &jobs.to_string()]);
        c.env("LINT", "1").env("ILEAN", "1").env_remove("OLD").env_remove("EARLY").env_remove("WATCHED");
        if !old.is_empty() {
            c.env("OLD", old).env("STOP", "1"); // STOP: nothing above a file that fails
        }
        // it says `@@`, file and outcome as soon as it is through with one
        let main = to == d.out;
        if main {
            c.env("LIVE", "1");
        }
        let mut child = c.stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().map_err(|e| format!("{}: {e}", d.builder))?;
        let lines = child.stdout.take().ok_or("no output")?;
        let (said, out) = std::thread::scope(|s| -> Res<_> {
            let lines = s.spawn(|| {
                let mut said = String::new();
                for l in BufReader::new(lines).split(b'\n').map_while(Result::ok).map(|l| String::from_utf8_lossy(&l).into_owned()) {
                    match l.strip_prefix("@@\t").and_then(|x| x.split_once('\t')) {
                        Some((f, "error")) => watch::built(f, Some(self.errors(f).first().map_or("no message".into(), |m| format!("{}: {}", m.line, m.text))), false),
                        Some((f, "ok" | "old")) => watch::built(f, None, false),
                        Some(_) => {}
                        None => said += &(l + "\n"),
                    }
                }
                said
            });
            let out = child.wait_with_output()?;
            Ok((lines.join().map_err(|_| "the reader broke off")?.trim().to_string(), out))
        })?;
        let rows = rows_since(&times, done)?.0;
        ended(out.status, &said, &rows).map_err(|e| format!("{} broke off: {e}: {}", d.builder, tail(&String::from_utf8_lossy(&out.stderr))))?;
        Ok((rows, said))
    }

    fn begin(&self, list: &str, old: &str, key: (u64, bool)) -> Res<Pass> {
        let (d, src) = (self.direct, format!("{}/{}", self.tree.config.tree, self.tree.config.src));
        let done = fs::metadata(format!("{}/times.tsv", d.out)).map_or(0, |m| m.len() as usize);
        let mut c = Command::new("setpriv");
        c.args(["--pdeathsig", "KILL", "python3", "-I", &d.builder, &src, &d.out, list, &d.jobs.to_string()]);
        c.env("LINT", "1").env("ILEAN", "1").env("LIVE", "1").env("ASIDE", self.aside.join("\n")).env_remove("OLD").env_remove("EARLY").env_remove("WATCHED"); // it hears of failures itself
        if !old.is_empty() {
            c.env("OLD", old).env("STOP", "1");
        }
        let mut child = c.stdout(Stdio::piped()).stderr(fs::File::create(format!("{}/builder.err", self.tree.state))?).spawn().map_err(|e| format!("{}: {e}", d.builder))?;
        let (lines, (tell, news), out) = (child.stdout.take().ok_or("no output")?, std::sync::mpsc::channel(), d.out.clone());
        watch::fresh();
        let reader = std::thread::spawn(move || {
            let mut said = String::new();
            for l in BufReader::new(lines).split(b'\n').map_while(Result::ok).map(|l| String::from_utf8_lossy(&l).into_owned()) {
                match l.strip_prefix("@@\t").and_then(|x| x.split_once('\t')) {
                    Some((f, how @ ("error" | "ok" | "old"))) => {
                        watch::built(f, (how == "error").then(|| errors_in(&out, f).first().map_or("no message".into(), |m| format!("{}: {}", m.line, m.text))), true);
                        let _ = tell.send((f.to_string(), how == "error"));
                    }
                    Some(_) => {}
                    None => said += &(l + "\n"),
                }
            }
            said
        });
        Ok(Pass { child, news: std::sync::Mutex::new(news), reader: Some(reader), key, start: std::time::Instant::now(), ready: None, done })
    }

    fn key(&self, run: &Run, all: bool) -> (u64, bool) {
        let on: Vec<_> = run.active(&[]).into_iter().map(|i| (run.edits[i].label(), &run.edits[i].put)).collect();
        (watch::hash(&(on, self.state())), all)
    }

    /// Processor seconds of what cannot be compiled in this pass, because it stands above a file that failed (OUT/now.json, a few seconds old).
    fn waiting(&self) -> Option<f64> {
        store::read::<serde_json::Value>(&format!("{}/now.json", self.direct.out)).ok()?["waiting_cpu"].as_f64()
    }

    /// Listens to the pass until a file fails that the search can deal with now, or the pass is over. After something was taken back it goes on for ten
    /// times as long as a start takes, so that starts cost a tenth at most, and to its end if little waits; failures heard meanwhile are dealt with first.
    fn listen(&mut self, key: (u64, bool)) -> Res<Heard> {
        loop {
            let Some(p) = self.pass.as_mut() else { return Ok(Heard::Again) };
            let same = p.key == key;
            // AGAIN: another number than ten, for the traps
            let times = std::env::var("AGAIN").ok().and_then(|x| x.parse().ok()).unwrap_or(10.);
            let due = p.ready.filter(|r| !same && p.start.elapsed().as_secs_f64() > times * r);
            if due.is_some_and(|r| self.waiting().is_none_or(|w| w >= times / 5. * r * self.direct.jobs as f64)) {
                let Some(p) = self.pass.as_ref() else { return Ok(Heard::Again) };
                say(format!("the pass begins again with what was taken back, after {} s", p.start.elapsed().as_secs()));
                self.pass = None;
                return Ok(Heard::Again);
            }
            let Some(p) = self.pass.as_mut() else { return Ok(Heard::Again) };
            match p.news.get_mut().map_err(|_| "a thread broke off")?.recv_timeout(std::time::Duration::from_secs(1)) {
                Ok((file, failed)) => {
                    p.ready.get_or_insert(p.start.elapsed().as_secs_f64());
                    if !failed || self.aside.contains(&file) {
                        continue;
                    }
                    // what a changed `open` can cure, or a file that was stopped: at the end, as ever
                    let (errors, text) = (self.errors(&file), self.tree.read(&file)?);
                    if errors.is_empty() || errors.iter().any(|e| e.text.contains("nknown namespace") || opens::at_line(&text, e.line) || meanings::listed(&e.text).is_some()) {
                        continue;
                    }
                    say(format!("{file} fails: looked into while the pass goes on"));
                    return Ok(Heard::Failed(Answer { green: false, errors, failed: vec![file], tail: "the pass went on".into() }));
                }
                Err(std::sync::mpsc::RecvTimeoutError::Timeout) => {}
                Err(_) => {
                    let mut p = self.pass.take().ok_or("no pass")?;
                    let said = p.reader.take().and_then(|r| r.join().ok()).ok_or("the reader broke off")?;
                    let (status, rows) = (p.child.wait()?, rows_since(&format!("{}/times.tsv", self.direct.out), p.done)?.0);
                    if let Err(e) = ended(status, &said, &rows) {
                        return Err(format!("{} broke off: {e}: {}", self.direct.builder, tail(&fs::read_to_string(format!("{}/builder.err", self.tree.state))?)).into());
                    }
                    if !same {
                        return Ok(Heard::Again);
                    }
                    return Ok(Heard::Ended(rows, said.trim().to_string()));
                }
            }
        }
    }

    /// For a try that needs the main folder: the pass goes on to its end first. What fails in it comes again in the next one.
    pub(crate) fn wait_for_pass(&mut self) {
        if let Some(p) = self.pass.take() {
            let start = std::time::Instant::now();
            while p.news.lock().is_ok_and(|n| n.recv().is_ok()) {}
            self.spent.1 += start.elapsed().as_secs_f64();
        }
    }

    pub(crate) fn errors(&self, file: &str) -> Vec<Message> {
        errors_in(&self.direct.out, file)
    }

    fn record(&self, run: &Run) -> Res {
        #[derive(Clone, Copy)]
        enum Outcome {
            Applied,
            Held,
            TakenBack,
        }
        let messages = cause::messages(&self.tree.state, &run.kind);
        let mut rows = Vec::<(&str, usize, &str, &str, Outcome, String)>::new();
        for e in &run.edits {
            let why = |c| messages.get(&(e.file.clone(), e.id.clone())).map_or_else(|| cause::reason(reason(c), &e.id), |m| cause::reason(m, &e.id));
            let (outcome, why) = e.taken_back.map_or((Outcome::Applied, String::new()), |c| (Outcome::TakenBack, why(c)));
            rows.push((&e.file, e.start, &e.id, &e.put, outcome, why));
        }
        rows.extend(self.plan.held.iter().map(|h| (h.file.as_str(), h.start, h.name.as_str(), "", Outcome::Held, h.why.clone())));
        rows.sort_by_key(|r| (r.0, r.1));
        let mut out = "file\tline\tcolumn\told\tnew\toutcome\twhy\n".to_string();
        let mut text = (String::new(), String::new());
        for (file, start, old, new, outcome, why) in rows {
            if text.0 != file {
                text = (file.into(), self.before(file)?);
            }
            let above = &text.1[..start];
            let outcome = match outcome {
                Outcome::Applied => "applied",
                Outcome::Held => "held",
                Outcome::TakenBack => "taken back",
            };
            let column = above.rsplit('\n').next().unwrap_or("").chars().count();
            out += &format!("{file}\t{}\t{column}\t{old}\t{}\t{outcome}\t{why}\n", above.matches('\n').count() + 1, new.split_whitespace().collect::<Vec<_>>().join(" "));
        }
        fs::create_dir_all(format!("{}/record", self.tree.state))?;
        auto_general::store::text(format!("{}/record/{}.tsv", self.tree.state, run.kind), out)
    }
}

fn reason(c: Cause) -> &'static str {
    match c {
        Cause::Compile => "something does not compile without it",
        Cause::Face => "something nobody edited changes without it",
        Cause::Axioms => "the axioms change without it",
        Cause::Dearer | Cause::Slower => "something gets much slower without it",
        Cause::Profile => "the profile does not want it",
    }
}

pub(crate) fn errors_in(out: &str, file: &str) -> Vec<Message> {
    let log = fs::read(format!("{out}/log/{}.log", file.trim_end_matches(".lean").replace('/', "."))).unwrap_or_default();
    errors(file, &String::from_utf8_lossy(&log))
}

pub(crate) fn cpu_of(out: &str) -> f64 {
    rows_since(&format!("{out}/times.tsv"), 0).map_or(0., |r| r.1)
}

/// The rows of times.tsv after its first `done` bytes, and their processor seconds.
fn rows_since(times: &str, done: usize) -> Res<(BTreeMap<String, Compiled>, f64)> {
    let table = fs::read_to_string(times).unwrap_or_default();
    let (mut rows, mut cpu) = (BTreeMap::new(), 0.);
    for l in table.get(done..).ok_or("times.tsv became shorter")?.lines() {
        let w: Vec<&str> = l.split('\t').collect();
        rows.insert(w[0].to_string(), Compiled::parse(w.get(1).unwrap_or(&""))?);
        cpu += w.get(3).and_then(|x| x.parse::<f64>().ok()).unwrap_or(0.);
    }
    Ok((rows, cpu))
}

/// Did the builder come to its end? Every call of it is asked here. Its code is 0 (every file is `ok`) or 1 (it looked at every file, but not every one is), any other number means it
/// broke off. A 1 can also come from Python, from `setpriv` or from what stands in front of the builder, and a 0 from a DRY run, so its last line must be there, too.
fn ended(status: std::process::ExitStatus, said: &str, rows: &BTreeMap<String, Compiled>) -> Res {
    let last = said.lines().any(|l| l.contains("; compiled now ") && !l.contains("STOPPED EARLY"));
    match status.code() {
        Some(0 | 1) if !last => Err(format!("it ended with {status}, but without its last line").into()),
        Some(0) if rows.values().any(|r| matches!(r, Compiled::Error | Compiled::Needs)) => Err("it says that all is well, but its table has a failed file".into()),
        Some(0 | 1) => Ok(()),
        _ => Err(format!("{status}").into()),
    }
}

/// `PATH/FILE.lean:LINE:COLUMN: error(...): TEXT`, with the lines after it.
fn errors(file: &str, log: &str) -> Vec<Message> {
    let (mut out, mut inside) = (Vec::<Message>::new(), false);
    for l in log.lines() {
        let place = l.split_once(".lean:").filter(|x| file.strip_suffix(".lean").is_some_and(|f| x.0.ends_with(f))).and_then(|(_, rest)| {
            let mut p = rest.splitn(3, ':');
            Some((p.next()?.parse::<usize>().ok()?, p.next()?.parse::<usize>().ok()?, p.next()?.trim_start()))
        });
        match (place, out.last_mut()) {
            (Some((line, _, text)), _) => {
                inside = text.starts_with("error");
                if inside {
                    out.push(Message { file: file.into(), line, text: text.split_once(": ").map_or(text, |x| x.1).into() });
                }
            }
            (None, Some(m)) if inside && !l.starts_with("USAGE ") => m.text += &format!("\n{l}"),
            _ => {}
        }
    }
    out
}

impl Project for Work<'_> {
    fn unwanted(&self, run: &Run) -> Res<Vec<(usize, String)>> {
        crate::columns::unwanted(run, self.kind, &self.tree.profile(self.kind.name())?, |f| self.before(f))
    }

    fn compile(&mut self, run: &mut Run, without: &[usize], scope: Scope) -> Res<Answer> {
        self.aside = run.aside.keys().cloned().collect();
        if self.pass.is_some() {
            if let Scope::One(f) = scope {
                let green = self.try_all(run, &[(without.to_vec(), false)], f)?[0];
                let errors: Vec<Message> = if green { vec![] } else { self.said.get(f).into_iter().flatten().map(|m| Message { file: m.file.clone(), line: m.line, text: m.text.clone() }).collect() };
                return Ok(Answer { green, errors, failed: if green { vec![] } else { vec![f.into()] }, tail: String::new() });
            }
            if let Scope::Below(f) = scope {
                let green = self.try_all(run, &[(without.to_vec(), true)], f)?[0];
                return Ok(Answer { green, errors: vec![], failed: if green { vec![] } else { vec![f.into()] }, tail: String::new() });
            }
        }
        let whole = matches!(scope, Scope::Edited | Scope::All);
        if whole {
            let _ = fs::remove_dir_all(format!("{}/tries", self.tree.state)); // no search is open
        }
        let mut ended = None;
        while whole && self.pass.is_some() && ended.is_none() {
            let key = self.key(run, scope == Scope::All);
            let stale = self.pass.as_ref().is_some_and(|p| p.key != key);
            match self.listen(key)? {
                // the pass still has the text from before something went back: that can have cured this file too, and then no other edit is at fault
                Heard::Failed(a) if stale => {
                    let now = self.compile(run, without, Scope::One(&a.failed[0]))?;
                    if !now.green {
                        return Ok(now);
                    }
                    say(format!("{}: well with what was taken back", a.failed[0]));
                }
                Heard::Failed(a) => return Ok(a),
                Heard::Ended(rows, said) => ended = Some((rows, said)),
                Heard::Again => {}
            }
        }
        let clock = std::time::Instant::now();
        if ended.is_none() && self.plan.cure && whole {
            let work: &mut Work = self;
            let old = format!("{}/before", work.tree.state);
            work.settle_names(run, without, true, false, |f| Ok(fs::read_to_string(format!("{old}/{f}"))?))?;
            store::write(&format!("{}/run-plan.json", self.tree.state), &self.plan)?;
        }
        self.write(run, without)?;
        self.record(run)?;
        let start = std::time::Instant::now();
        let one = |f: &str| BTreeSet::from([f.to_string()]);
        let (what, wanted, old) = match scope {
            Scope::Edited => ("edited files", self.plan.only.clone(), "1"),
            Scope::All => ("all", self.plan.only.clone(), ""),
            Scope::One(f) => ("halving", one(f), "try"),
            Scope::Below(f) => ("halving", one(f), ""),
        };
        let (list, count) = self.list(&wanted)?;
        if let Scope::One(f) | Scope::Below(f) = scope {
            let m = f.trim_end_matches(".lean").replace('/', ".");
            for end in ["own", "key"] {
                let _ = fs::remove_file(format!("{}/log/{m}.{end}", self.direct.out)); // compiled in any case
            }
        }
        if whole && self.pass.is_none() { watch::fresh() }
        // BESIDE=1: a failure is looked into while the pass goes on (traps-low.sh)
        let (mut rows, mut said) = if let Some(e) = ended { e } else if whole && std::env::var("BESIDE").is_ok_and(|x| x == "1") {
            let key = self.key(run, scope == Scope::All);
            say(format!("texts and list written in {} s", clock.elapsed().as_secs()));
            self.pass = Some(self.begin(&list, old, key)?);
            match self.listen(key)? {
                Heard::Failed(a) => return Ok(a),
                Heard::Ended(rows, said) => (rows, said),
                Heard::Again => return Err("the pass is gone".into()),
            }
        } else {
            self.build(&list, old)?
        };
        let of = |rows: &BTreeMap<String, Compiled>, c: Compiled| rows.iter().filter(|r| *r.1 == c).map(|r| r.0.clone()).collect::<Vec<_>>();
        if of(&rows, Compiled::Error).iter().any(|f| self.errors(f).is_empty()) {
            say("a file failed without a message (stopped?): once more");
            let again = self.build(&list, old)?;
            rows.extend(again.0);
            said = again.1;
        }
        // a name leaves an `open` for good only if nothing new is wrong then
        let first: BTreeMap<String, Vec<Message>> = of(&rows, Compiled::Error).into_iter().map(|f| (f.clone(), self.errors(&f))).collect();
        let closed = self.plan.closed.len();
        let mut seen = watch::Seen::default();
        seen.first(&self.state());
        while { let red = of(&rows, Compiled::Error); !red.is_empty() && (self.learn(run, without, &red)? | self.close(run, without, &red)?) && seen.first(&self.state()) } {
            self.write(run, without)?;
            let again = self.build(&self.list(&wanted)?.0, old)?;
            rows.extend(again.0);
            said = again.1;
        }
        let red = of(&rows, Compiled::Error);
        let worse: BTreeSet<String> = self.plan.closed[closed..].iter().map(|c| c.file.clone()).filter(|f| red.contains(f) && first.get(f).is_some_and(|was| meanings::worse(was, &self.errors(f)))).collect();
        self.reopen(closed, &worse)?;
        let errors = |f: &String| if worse.contains(f) { first[f].iter().map(|m| Message { file: m.file.clone(), line: m.line, text: m.text.clone() }).collect() } else { self.errors(f) };
        let green = red.is_empty() && of(&rows, Compiled::Needs).is_empty();
        // with OLD the builder tries a file though an import of it failed; without an older compiled file of that one it can say nothing
        let lack = red.iter().filter(|f| self.errors(f).iter().all(|e| e.text.starts_with("object file") && e.text.contains("does not exist"))).count();
        say(format!("{what}, {count} files: {}, {} fail{}, {} s; {said}", if green { "green" } else { "red" }, red.len(), if lack == 0 { String::new() } else { format!(" ({lack} of them only because an import has no compiled file)") }, start.elapsed().as_secs()));
        // A file above one that fails is not judged: a name can be missing there only because the lower one has no new compiled file. It comes
        // again when that one is mended. The lowest ones are always judged, so every round takes something back.
        let (mut all, mut failed) = (vec![], vec![]);
        for f in &red {
            let above = self.above(f)?;
            if !red.iter().any(|r| above.contains(r)) {
                failed.push(f.clone());
                all.extend(errors(f));
            }
        }
        if failed.len() < red.len() {
            say(format!("{} of them stand above another one that fails: not judged yet", red.len() - failed.len()));
        }
        Ok(Answer { green, errors: all, failed, tail: said })
    }

    fn tries(&mut self, run: &mut Run, asked: &[(Vec<usize>, bool)], file: &str) -> Res<Vec<bool>> {
        self.try_all(run, asked, file)
    }

    fn state(&self) -> u64 {
        watch::hash(&serde_json::to_string(&self.plan).unwrap_or_default())
    }

    /// By the lines of the untouched text, as fitted to 27,939 compiled files of gln.
    fn price(&self, run: &Run, file: Option<&str>, below: bool) -> f64 {
        let guess = |f: &str| 3. + 0.014 * self.before(f).map_or(0, |t| t.lines().count()) as f64;
        let edited: BTreeSet<&str> = run.active(&[]).into_iter().map(|i| run.edits[i].file.as_str()).collect();
        let Some(file) = file else { return edited.into_iter().map(guess).sum() };
        let log = fs::read(format!("{}/log/{}.log", self.direct.out, file.trim_end_matches(".lean").replace('/', "."))).unwrap_or_default();
        let took = String::from_utf8_lossy(&log).lines().rev().find_map(|l| l.strip_prefix("USAGE ")?.split(' ').next()?.parse().ok()).unwrap_or(0.);
        let above = if below { self.above(file).unwrap_or_default() } else { BTreeSet::new() };
        watch::price(guess(file), took) + edited.into_iter().filter(|f| *f != file && above.contains(*f)).map(guess).sum::<f64>()
    }

    fn likely(&self, run: &Run, file: &str) -> Vec<usize> {
        near::likely(&run.edits, &self.errors(file), &self.tree.read(file).unwrap_or_default())
    }

    fn followers(&self, run: &Run) -> Vec<usize> {
        near::followers(&run.edits)
    }

    fn beside(&self) -> bool {
        self.pass.is_some()
    }

    fn took(&mut self) -> (f64, f64) {
        std::mem::take(&mut self.spent)
    }

    fn room(&self, file: &str) -> usize {
        self.free(file).min(if self.pass.is_some() { 4 } else { usize::MAX })
    }

    fn blame(&self, error: &Message, edits: &[&Edit]) -> Vec<usize> {
        let brought: BTreeSet<usize> = self.brought(error, edits).into_iter().flat_map(|b| b.1).collect();
        if !brought.is_empty() {
            return brought.into_iter().collect();
        }
        let near = self.above(&error.file).unwrap_or_default();
        let near: Vec<usize> = (0..edits.len()).filter(|&i| files(edits[i]).any(|f| *f == error.file || near.contains(f))).collect();
        let some: Vec<&Edit> = near.iter().map(|&i| edits[i]).collect();
        if matches!(self.kind, Kind::Assume | Kind::Weaken) {
            let old = self.before(&error.file).unwrap_or_default();
            return assume::blame(error, &some, &old).into_iter().map(|k| near[k]).collect();
        }
        if self.kind == Kind::Cover || self.tree.config.direct.as_ref().is_some_and(|d| d.order.is_some()) {
            let hit = crate::cover::blame(error, &some, &self.before(&error.file).unwrap_or_default(), &self.tree.read(&error.file).unwrap_or_default());
            if hit.len() == 1 {
                return vec![near[hit[0]]];
            }
        }
        self.kind.blame(error, &some).into_iter().map(|k| near[k]).collect()
    }

    /// Also where it brings an import, and where the cure of a name stands that it asked for.
    fn touches(&self, edit: &Edit) -> BTreeSet<String> {
        let label = edit.label();
        let users = self.plan.merges.get(&label).into_iter().flat_map(|m| m.users.iter().map(|u| &u.0));
        files(edit).chain(users).chain(self.plan.cures.iter().filter(|c| c.with.contains(&label)).map(|c| &c.file)).cloned().collect()
    }

    fn above(&self, file: &str) -> Res<BTreeSet<String>> {
        if self.direct.list.is_none() {
            return self.tree.above(file);
        }
        let (mut todo, mut seen) = (vec![file.trim_end_matches(".lean").replace('/', ".")], BTreeSet::new());
        while let Some(m) = todo.pop() {
            todo.extend(self.old.get(&m).into_iter().flatten().filter(|i| self.all.get(*i).is_some_and(|f| seen.insert(f.clone()))).cloned());
        }
        Ok(seen)
    }

    /// Statements and values that nobody edited and that say something else now. Not counted: other proofs in a statement, fewer assumptions
    /// (Lean leaves out what the new proof does not need), a notation, one of two equal definitions for the other.
    fn check(&mut self, run: &Run, without: &[usize], only: Option<Cause>) -> Res<Vec<Finding>> {
        if only.is_some_and(|c| c != Cause::Face) || !self.plan.only.is_empty() || self.direct.list.is_some() {
            return Ok(vec![]);
        }
        let (facts, modules) = (self.tree.facts()?, self.tree.modules());
        let edited: BTreeSet<&str> = run.active(without).iter().flat_map(|&i| run.edits[i].names.iter().map(String::as_str)).collect();
        let about: HashMap<String, bool> = facts.iter().flat_map(|(m, f)| f.iter().map(|f| (face_name(m, &f.n), f.w.iter().any(|w| edited.contains(public(w)))))).collect();
        let (says, now) = (meaning(&facts), face(facts));
        let (mut out, mut same) = (vec![], [0; 2]);
        for (n, old) in &self.plan.face {
            let new = now.get(n);
            if new == Some(old) || generated(n) || n.contains("_aux_") || prefixes(public(n)).any(|p| edited.contains(p)) {
                continue;
            }
            let about = about.get(n).copied().unwrap_or(false);
            if let (Some(new), Some(was), Some(is)) = (new, self.plan.meaning.get(n), says.get(n)) {
                if new.1 == old.1 && !new.4 && (says_it(was, is) || about && !self.plan.merges.is_empty()) {
                    same[(is.len() < was.len()) as usize] += 1;
                    continue;
                }
            }
            out.push(Finding {
                cause: Cause::Face,
                file: modules.get(&old.0).cloned(),
                what: public(n).into(),
                message: format!("a declaration nobody edited {}", if new.is_none() { "is missing" } else if about { "is about one that was edited" } else { "says something else" }),
                numbers: None,
                blame: if about { Blame::Nobody } else { Blame::Unknown },
            });
        }
        if only.is_none() && same != [0; 2] {
            say(format!("nobody edited them, and they say the same: {} statements with another proof or name in them, {} with fewer assumptions", same[0], same[1]));
        }
        Ok(out)
    }
}

/// The edits of a kind, and what it leaves alone. `inside`: only declarations of these files, if any are named.
fn find(tree: &Tree, d: &Direct, kind: Kind, inside: &BTreeSet<String>) -> Res<Found> {
    let plain = |(edits, held)| Found { edits, held, ..Default::default() };
    let inside = &if inside.is_empty() { BTreeSet::new() } else { inside | &d.also };
    let blocks = || Blocks::read(tree);
    let mut found = match (kind, &d.list) {
        (Kind::Drop, Some(list)) => {
            let (edits, held, files) = listed::edits(tree, d, list, inside)?;
            Found { edits, held, files, ..Default::default() }
        }
        (Kind::Drop | Kind::Cover | Kind::Assume | Kind::Weaken, None) if d.equal.is_some() || d.order.is_some() => return Err("`equal` and `order` in config.json are for `dedup` only".into()),
        (_, Some(_)) => return Err("`list` in config.json is for `drop` only".into()),
        (Kind::Drop, None) => plain(drop_unused(tree, &blocks()?, d, inside)?),
        (Kind::Dedup, None) if d.order.is_some() && d.equal.is_some() => return Err("`equal` and `order` in config.json: one run each, `equal` first".into()),
        (Kind::Dedup, None) if d.order.is_some() => crate::cover::cover(tree, &blocks()?, d, inside, d.order.as_deref())?,
        (Kind::Dedup, None) => dedup(tree, &blocks()?, d, inside)?,
        (Kind::Cover, None) => crate::cover::cover(tree, &blocks()?, d, inside, None)?,
        (Kind::Assume, None) => plain(assume(tree, &blocks()?, d, inside)?),
        (Kind::Weaken, None) => plain(weaken(tree, &blocks()?, d, inside)?),
        _ => return Err("this kind needs Lake".into()),
    };
    let back = Record(format!("{}/record.tsv", tree.state)).taken_back();
    // what rests on one that was taken back is left alone with it
    let old = |e: &&Edit| back.contains(&(kind.name().into(), e.file.clone(), e.id.clone()));
    let mut out = found.edits.iter().filter(old).map(|e| e.label()).collect();
    found.held.extend(found.edits.iter().filter(old).map(|e| Held { file: e.file.clone(), start: e.start, name: e.id.clone(), why: "taken back in an earlier run (record.tsv)".into() }));
    crate::ahead::without(&mut found, &mut out);
    if d.list.is_none() && kind != Kind::Drop {
        crate::ahead::check(tree, &mut found)?;
    }
    Ok(found)
}

fn opened(tree: &Tree) -> Res<BTreeSet<String>> {
    const OPEN: [&str; 6] = ["open", "p2m_open", "p2m_open_scoped", "p2m_reactivate", "p2m_export", "p2m_export_all"];
    let mut out = BTreeSet::new();
    for path in tree.modules().values() {
        let text = tree.read(path)?;
        let mut inside = false; // the names can stand on the lines below
        for line in text.lines() {
            inside = words(line).any(|w| OPEN.contains(&w.1)) || inside && line.starts_with([' ', '\t']);
            if !inside {
                continue;
            }
            out.extend(tokens(line).filter_map(|t| t.rsplit('.').next()).map(String::from));
        }
    }
    Ok(out)
}

fn direct(tree: &Tree) -> Res<&Direct> {
    Ok(tree.config.direct.as_ref().ok_or("config.json has no `direct`")?)
}

fn asked(tree: &Tree, order: &Order) -> Res<BTreeSet<String>> {
    let out: BTreeSet<String> = order.finds.as_ref().map_or(Ok(String::new()), fs::read_to_string)?.lines().map(|l| l.trim().to_string()).filter(|l| !l.is_empty()).collect();
    let there: BTreeSet<String> = tree.modules().into_values().collect();
    let no: Vec<&str> = out.difference(&there).map(String::as_str).collect();
    if !no.is_empty() {
        return Err(format!("{} files asked for are not in the tree: {}", no.len(), no.iter().take(5).copied().collect::<Vec<_>>().join(" ")).into());
    }
    Ok(out)
}

/// Writes STATE/plan.tsv: names, file, first and last byte, lines, other places, reason if it is left alone, other files; and says
/// (with the new texts in STATE/after/) how many lines of code the files lose, with the new `import` and `open` lines counted.
pub fn plan(tree: &Tree, order: &Order) -> Res {
    let (d, kind) = (direct(tree)?, Kind::parse(order.kind)?);
    let Found { edits, held, merges, files: rest } = find(tree, d, kind, &asked(tree, order)?)?;
    let fits = crate::rows::begin(tree, d, kind, &asked(tree, order)?, &edits, &held);
    let other = |e: &Edit| files(e).skip(1).chain(merges.get(&e.label()).into_iter().flat_map(|m| m.users.iter().map(|u| &u.0))).map(String::as_str).collect::<BTreeSet<_>>().into_iter().collect::<Vec<_>>().join(" ");
    let mut out: String = edits.iter().map(|e| format!("{}\t{}\t{}\t{}\t{}\t{}\t\t{}\n", e.id, e.file, e.start, e.end, e.lines, e.also.len(), other(e))).collect();
    held.iter().for_each(|h| out += &format!("{}\t{}\t{}\t\t\t\t{}\t\n", h.name, h.file, h.start, h.why));
    auto_general::store::text(format!("{}/plan.tsv", tree.state), out)?;
    let mut why = Left::new();
    held.iter().for_each(|h| *why.entry(h.why.split(" | ").next().unwrap_or("").into()).or_default() += 1);
    println!("{} edits, {} lines, {} other places; left alone: {why:?}", edits.len(), edits.iter().map(|e| e.lines).sum::<usize>(), edits.iter().map(|e| e.also.len()).sum::<usize>());
    let spaces = if d.list.is_some() { BTreeSet::new() } else { opened(tree)? };
    let mut work = Work { tree, direct: d, kind, plan: Plan { held, opened: spaces, face: Face::new(), meaning: Meaning::new(), only: BTreeSet::new(), files: rest, merges, imports: tree.imports()?, unknown: vec![], closed: vec![], refused: BTreeSet::new(), cures: vec![], cure: false }, old: HashMap::new(), all: tree.modules(), aside: vec![], spaces: OnceLock::new(), loads: OnceLock::new(), names: OnceLock::new(), pass: None, said: HashMap::new(), spent: (0., 0.) };
    work.old = work.all.iter().map(|(m, f)| Ok((m.clone(), tree.imports_of(f)?))).collect::<Res<_>>()?;
    let (mut net, mut gone, mut hollow) = (0, 0, vec![]);
    let _ = fs::remove_dir_all(format!("{}/after", tree.state));
    let mut run = Run { edits, ..Default::default() };
    if order.names {
        let _ = fs::remove_dir_all(format!("{}/names/old", tree.state));
        work.settle_names(&mut run, &[], order.cure, order.cure, |f| tree.read(f))?;
        let place = |e: &Edit| format!("{}\t{}\t{}\t{}\t{}\t{}\t\t{}\n", e.id, e.file, e.start, e.end, e.lines, e.also.len(), files(e).skip(1).chain(work.plan.merges.get(&e.label()).into_iter().flat_map(|m| m.users.iter().map(|u| &u.0))).map(String::as_str).collect::<BTreeSet<_>>().into_iter().collect::<Vec<_>>().join(" "));
        let held = work.plan.held.iter().map(|h| format!("{}\t{}\t{}\t\t\t\t{}\t\n", h.name, h.file, h.start, h.why));
        if order.cure { auto_general::store::text(format!("{}/plan.tsv", tree.state), run.edits.iter().map(place).chain(held).collect::<String>())? }
    }
    let (texts, gone_files, far) = work.first(&mut run, |f| tree.read(f))?;
    work.reordered(&texts, &gone_files, |f| tree.read(f))?;
    if d.list.is_some() { work.left(&texts, &gone_files, |f| tree.read(f))? }
    let modules: HashMap<&String, &String> = work.all.iter().map(|(m, f)| (f, m)).collect();
    let (mut opens, light) = (String::new(), work.plan.files.light.iter().filter(|f| texts.contains_key(*f)).count());
    for (file, new) in texts {
        let old = tree.read(&file)?;
        let goes = modules.get(&file).is_some_and(|m| gone_files.contains(*m));
        net += code_lines(&blank(&old)) as isize - if goes { 0 } else { code_lines(&blank(&new)) as isize };
        if goes {
            gone += 1;
        } else if d.list.is_some() && hollow::empty(&new) && work.plan.files.stay.contains(&file) {
            hollow.push(file.clone());
        } else {
            let stay: BTreeSet<String> = opens::wanted(&new).into_iter().collect();
            opens::wanted(&old).into_iter().filter(|w| !stay.contains(w)).for_each(|w| opens += &format!("{file}\t{w}\n"));
        }
        let to = format!("{}/after/{file}", tree.state);
        fs::create_dir_all(to.rsplit_once('/').map_or("", |x| x.0))?;
        auto_general::store::text(to, new)?;
    }
    println!("{} names leave `open` commands of other files or their own (opens.tsv); {} files outside the tree open what goes; {light} files change and are not compiled", opens.lines().count(), far.len());
    auto_general::store::text(format!("{}/opens.tsv", tree.state), opens + &far.iter().map(|(f, n)| format!("{f}\t{n}\tnot in the tree\n")).collect::<String>())?;
    println!("net: {net} lines of code; {gone} files go whole; {} files of the tree cannot be compiled in it", work.plan.files.light.len());
    if !hollow.is_empty() {
        println!("empty, but imported by a file that is not compiled: {}", hollow.join(" "));
    }
    fits
}

/// One pass; compiles, takes back and goes on until a full call of the builder is green.
/// The work of a run that is there, to ask it things; nothing is compiled.
pub(crate) fn for_measuring<'a>(tree: &'a Tree, state: &str) -> Res<Work<'a>> {
    let (plan, all) = (store::read(&format!("{state}/run-plan.json"))?, tree.modules_in(&format!("{state}/before")));
    let mut work = Work { tree, direct: direct(tree)?, kind: Kind::parse("drop")?, plan, old: HashMap::new(), all, aside: vec![], spaces: OnceLock::new(), loads: OnceLock::new(), names: OnceLock::new(), pass: None, said: HashMap::new(), spent: (0., 0.) };
    work.old = work.all.iter().map(|(m, f)| Ok((m.clone(), listed::imports(&fs::read_to_string(format!("{state}/before/{f}"))?)))).collect::<Res<_>>()?;
    Ok(work)
}

pub fn run(tree: &Tree, order: &Order) -> Res {
    let (path, plan_path, d) = (format!("{}/run.json", tree.state), format!("{}/run-plan.json", tree.state), direct(tree)?);
    let (kind, settings) = (Kind::parse(order.kind)?, tree.profile(order.kind)?);
    let mut run: Run = if fs::exists(&path)? { store::read(&path)? } else { Run { path: path.clone(), kind: order.kind.into(), pass: 1, ..Default::default() } };
    if run.kind != order.kind {
        return Err(format!("an unfinished run of {} is in {path}", run.kind).into());
    }
    if run.ready {
        say(format!("going on with the run in {path}"));
    } else {
        let inside = asked(tree, order)?;
        let plan = Plan { held: vec![], opened: BTreeSet::new(), face: Face::new(), meaning: Meaning::new(), only: BTreeSet::new(), files: Default::default(), merges: BTreeMap::new(), imports: tree.imports()?, unknown: vec![], closed: vec![], refused: BTreeSet::new(), cures: vec![], cure: false };
        let mut work = Work { tree, direct: d, kind, plan, old: HashMap::new(), all: BTreeMap::new(), aside: vec![], spaces: OnceLock::new(), loads: OnceLock::new(), names: OnceLock::new(), pass: None, said: HashMap::new(), spent: (0., 0.) };
        if d.list.is_none() {
            let (list, _) = work.list(&BTreeSet::new())?;
            let (rows, said) = work.build(&list, "")?;
            if rows.values().any(|c| *c != Compiled::Ok) {
                return Err(format!("the untouched files do not compile: {said}").into());
            }
            say(format!("before: {said}"));
            let facts = tree.facts()?;
            work.plan.meaning = meaning(&facts);
            // a notation says nothing by itself: what it stands for is in the statements that use it
            let syntax: BTreeSet<String> = face(facts.iter().map(|(m, f)| (m.clone(), f.iter().filter(|f| f.y).cloned().collect())).collect()).into_keys().collect();
            work.plan.face = face(facts);
            work.plan.face.retain(|n, _| !syntax.contains(n));
        }
        Found { edits: run.edits, held: work.plan.held, merges: work.plan.merges, files: work.plan.files } = find(tree, d, kind, &inside)?;
        crate::rows::begin(tree, d, kind, &inside, &run.edits, &work.plan.held)?;
        work.plan.opened = if d.list.is_some() { BTreeSet::new() } else { opened(tree)? };
        if !inside.is_empty() || d.list.is_some() {
            // the files with an edited declaration, and those that import one directly
            let edited: BTreeSet<&String> = run.edits.iter().map(|e| &e.file).collect();
            let touched: BTreeSet<&String> = run.edits.iter().flat_map(files).chain(work.plan.merges.values().flat_map(|m| m.users.iter().map(|u| &u.0))).collect();
            let modules = tree.modules();
            let users = tree.imports()?.into_iter().filter(|(m, q)| touched.contains(&modules[m]) || edited.contains(&modules[m]) || q.iter().any(|i| edited.contains(&modules[i])));
            work.plan.only = users.map(|(m, _)| modules[&m].clone()).filter(|f| !work.plan.files.light.contains(f)).collect();
        }
        store::all(tree.modules().values().map(|f| Ok((format!("{}/before/{f}", tree.state), Some(tree.read(f)?.into_bytes())))))?;
        work.all = tree.modules();
        work.old = work.all.iter().map(|(m, f)| Ok((m.clone(), tree.imports_of(f)?))).collect::<Res<_>>()?;
        if order.names && kind == Kind::Dedup {
            // the check reads the compiled files of the untouched text; the builder replaces files, it does not write into them
            let to = format!("{}/names", tree.state);
            let _ = fs::remove_dir_all(format!("{to}/old"));
            fs::create_dir_all(format!("{to}/old"))?;
            for x in ["lib", "ilean"] {
                if !Command::new("cp").args(["-al", &format!("{}/{x}", d.out), &format!("{to}/old/{x}")]).status()?.success() { return Err("the compiled files could not be linked".into()) }
            }
            store::settle([to.as_str()])?;
            work.plan.cure = order.cure;
            work.settle_names(&mut run, &[], order.cure, order.cure, |f| tree.read(f))?;
        }
        if !work.plan.only.is_empty() {
            // whatever else changes: an `open`, an import
            let (texts, gone, _) = work.first(&mut run, |f| tree.read(f))?;
            let moved = work.reordered(&texts, &gone, |f| tree.read(f))?;
            if kind == Kind::Drop {
                work.plan.only.extend(moved.into_iter().filter(|f| !work.plan.files.light.contains(f)).collect::<Vec<_>>());
            }
            let changed = texts.into_iter().filter(|(f, t)| tree.read(f).ok().as_ref() != Some(t)).map(|x| x.0).filter(|f| !work.plan.files.light.contains(f));
            work.plan.only.extend(changed.collect::<Vec<_>>());
        }
        if work.plan.only.is_empty() && d.list.is_some() { work.first(&mut run, |f| tree.read(f))?; }
        store::write(&plan_path, &work.plan)?;
        run.ready = true;
        run.save()?;
        say(format!("{} edits, {} left alone, {} files to compile (0: all)", run.edits.len(), work.plan.held.len(), work.plan.only.len()));
    }
    let mut work = Work { tree, direct: d, kind, plan: store::read(&plan_path)?, old: HashMap::new(), all: BTreeMap::new(), aside: vec![], spaces: OnceLock::new(), loads: OnceLock::new(), names: OnceLock::new(), pass: None, said: HashMap::new(), spent: (0., 0.) };
    work.all = tree.modules_in(&format!("{}/before", tree.state));
    work.old = work.all.iter().map(|(m, f)| Ok((m.clone(), listed::imports(&work.before(f)?)))).collect::<Res<_>>()?;
    let record = Record(format!("{}/record.tsv", tree.state));
    let mut rounds = Rounds { project: work, settings: &settings, record: &record, limit: order.limit.max(20), clock: std::env::var("SEARCH_MIN").ok().and_then(|x| x.parse().ok()).unwrap_or(40.) * 60. };
    if run.settled {
        rounds.project.write(&mut run, &[])?; // stopped at the very end: the texts are what the record says, whatever happened to them
    } else {
        rounds.settle(&mut run)?;
    }
    let (texts, gone) = rounds.project.after(&mut run, &[], |f| rounds.project.before(f))?;
    rounds.project.reordered(&texts, &gone, |f| rounds.project.before(f))?;
    if d.list.is_some() { rounds.project.left(&texts, &gone, |f| rounds.project.before(f))? }
    rounds.project.record(&run)?;
    crate::rows::end(tree, d, kind, &run, &rounds.project.plan)?;
    run.noted.iter().try_for_each(|r| record.add(r))?;
    let made = run.active(&[]).len();
    say(format!("GREEN: {made} edits, {} taken back, {} left alone, {} statements say something else though nobody edited them; {} rounds, {} builds", run.edits.len() - made, rounds.project.plan.held.len(), run.noted.len(), run.rounds, run.builds));
    let time = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH)?.as_secs();
    store::moved(&path, &format!("{}/done-{time}-{}.json", tree.state, run.kind))
}

/// The piece that goes with a word: the word and the space before it, or behind it when it is the first one between quotes.
pub fn word_place(text: &str, file: &str, start: usize, end: usize) -> Place {
    let (a, b) = match (text[..start].ends_with(' '), text[end..].starts_with(' ')) {
        (true, _) => (start - 1, end),
        (false, true) => (start, end + 1),
        _ => (start, end),
    };
    Place { file: file.into(), start: a, end: b, put: String::new() }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn errors_of_one_log() {
        let log = "/x/T/A.lean:3:4: warning: w\nmore\n/x/T/A.lean:5:0: error(lean.unknownIdentifier): Unknown identifier `a.b`\n  tail\n/x/T/A.lean:7:1: error: unsolved goals\nx : Nat\nUSAGE 1 2\n";
        let e = errors("T/A.lean", log);
        assert_eq!(e.iter().map(|m| (m.line, m.text.as_str())).collect::<Vec<_>>(), [(5, "Unknown identifier `a.b`\n  tail"), (7, "unsolved goals\nx : Nat")]);
    }
}
