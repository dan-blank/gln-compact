//! One run: passes of find, edit, compile, take back, commit, until a pass finds nothing.
use crate::{
    blocks::Blocks,
    columns::unwanted,
    kinds::{Kind, Wanted},
    measured::Cost,
    metrics::{change, measure},
    text::*,
    tree::{Fact, Tree, tail},
};
use auto_general::{
    Res,
    edit::{Edit, Places, apply, disjoint},
    record::Record,
    rounds::{Answer, Blame, Finding, Message, Project, Rounds, Run, Scope},
    say,
    settings::{CAUSES, Cause, Settings},
    store,
};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
};

/// What must not change: module and name -> kind, statement, value (of a definition), `sorry`; and is it without a place in
/// the source, that is, generated?
pub type Face = BTreeMap<String, (String, String, String, String, bool, bool)>;

/// Module and name: the private name of a file compiled outside its package has the folder in it.
pub fn face_name(m: &str, n: &str) -> String {
    if n.starts_with("_private.") { format!("_private.{m}.0.{}", public(n)) } else { n.into() }
}

/// What `c` of a declaration says, by the names of `face`.
pub type Meaning = BTreeMap<String, Vec<String>>;

pub fn meaning(facts: &BTreeMap<String, Vec<Fact>>) -> Meaning {
    facts.iter().flat_map(|(m, f)| f.iter().filter(|c| !c.c.is_empty()).map(move |c| (face_name(m, &c.n), c.c.clone()))).collect()
}

/// Does the one now say the same with the same assumptions or fewer? Proofs in a statement do not count: two of the same are equal.
pub fn says_it(old: &[String], now: &[String]) -> bool {
    let mut left = now.get(1..).unwrap_or(&[]).to_vec();
    old.iter().skip(1).for_each(|a| _ = left.iter().position(|b| a == b).map(|k| left.remove(k)));
    !old.is_empty() && old.first() == now.first() && left.is_empty()
}


pub struct Job<'a> {
    tree: &'a Tree,
    kind: Kind,
    settings: &'a Settings,
    face: Face,
    axioms: Vec<String>,
    costs: BTreeMap<String, Cost>,
}

pub fn face(facts: BTreeMap<String, Vec<Fact>>) -> Face {
    facts.into_iter().flat_map(|(m, f)| f.into_iter().map(move |c| (face_name(&m, &c.n), (m.clone(), c.k, c.t, c.v, c.x, c.r.is_none())))).collect()
}

/// Names Lean makes for itself, numbered by circumstances: `_...`, `match_1`, `eq_def`, `rec`, `below_2`, ...
pub fn generated(name: &str) -> bool {
    const PLAIN: [&str; 7] = ["eq_def", "congr_simp", "rec", "below", "brecOn", "casesOn", "noConfusion"];
    let part = |c: &str| {
        let stem = c.trim_end_matches(|x: char| x.is_ascii_digit());
        let stem = if stem.len() < c.len() { stem.strip_suffix('_') } else { None };
        c.starts_with('_') || c.starts_with("sizeOf") || PLAIN.contains(&c)
            || stem.is_some_and(|s| PLAIN.contains(&s) || ["match", "eq", "proof"].contains(&s))
    };
    name.contains("_simp_") || name.contains("_@") || public(name).split('.').skip(1).any(part)
}

fn heartbeats(cost: &Cost, name: &str) -> f64 {
    let hb = cost.hb.iter().flatten();
    hb.filter(|(k, _)| ends(k, name) || ends(name, k)).map(|x| *x.1 as f64).sum::<f64>() * 1000. + 0. // raw ones; an empty sum is -0
}

impl Job<'_> {
    fn write(&self, run: &mut Run, without: &[usize]) -> Res {
        let on = run.active(without);
        let mut opened: Option<BTreeSet<String>> = None;
        let mut texts = vec![];
        for file in run.edits.iter().map(|e| e.file.clone()).collect::<BTreeSet<_>>() {
            let old = self.tree.git(&["show", &format!("{}:{file}", run.base)])?;
            let mine: Vec<usize> = on.iter().copied().filter(|&i| run.edits[i].file == file).collect();
            let mut new = apply(&file, &old, &mut run.edits, &mine);
            if self.kind == Kind::DeleteUnused && !mine.is_empty() {
                if opened.is_none() {
                    let mut names = BTreeSet::new();
                    for path in self.tree.modules().values() {
                        let text = self.tree.read(path)?;
                        let opens = text.lines().filter_map(|l| l.trim_start().strip_prefix("open "));
                        names.extend(opens.flat_map(tokens).map(|w| w.rsplit('.').next().unwrap_or(w).to_string()));
                    }
                    opened = Some(names);
                }
                let opened = opened.as_ref().ok_or("no list of opened namespaces")?;
                if without_empty(&old, opened).is_none() {
                    new = without_empty(&new, opened).unwrap_or(new);
                }
                new = new.trim_end_matches('\n').to_string() + "\n";
            }
            if new != self.tree.read(&file)? {
                texts.push(Ok((self.tree.full(&file), Some(new.into_bytes()))));
            }
        }
        store::all(texts)
    }

    /// Names in the source of a declaration, also the beginnings of names with dots.
    fn source_names(&self, file: &str, facts: &[Fact], name: &str) -> Res<BTreeSet<String>> {
        let text = self.tree.read(file)?;
        let places = Places::new(&text);
        let range = facts.iter().find(|f| f.n == name).and_then(|f| f.r).map(|r| places.chars(r[0], r[1])..places.chars(r[2], r[3]));
        Ok(range.map(|r| tokens(&text[r]).flat_map(prefixes).map(String::from).collect()).unwrap_or_default())
    }

    /// Declarations that nobody edited and that are different now.
    fn check_face(&self, run: &Run, on: &[usize]) -> Res<Vec<Finding>> {
        let (facts, modules) = (self.tree.facts()?, self.tree.modules());
        let now = face(facts.clone());
        let gone: BTreeSet<(&str, &str)> = on.iter().flat_map(|&i| run.edits[i].names.iter().map(move |n| (run.edits[i].file.as_str(), n.as_str()))).collect();
        let mut out = vec![];
        for n in self.face.keys().chain(now.keys().filter(|n| !self.face.contains_key(*n))) {
            let (old, new) = (self.face.get(n), now.get(n));
            let Some(any) = old.or(new).filter(|_| old != new) else { continue };
            let (file, short) = (modules.get(&any.0).map_or("", |f| f), public(n));
            let deleted = gone.contains(&(file, short)) || any.5 && prefixes(short).any(|p| gone.contains(&(file, p)));
            if deleted || generated(n) {
                continue;
            }
            let names = self.source_names(file, facts.get(&any.0).map_or(&[], |f| f), n)?;
            let hit: Vec<usize> = on.iter().copied().filter(|&i| {
                let e = &run.edits[i];
                e.file == file && e.within.iter().any(|w| w == short) || e.names.iter().any(|x| names.iter().any(|t| ends(x, t)))
            }).collect();
            let what = match (old, new) {
                (Some(_), None) => "is missing",
                (None, _) => "is new",
                (Some(o), Some(w)) if o.2 != w.2 => "has another statement",
                (Some(o), Some(w)) if o.3 != w.3 => "has another value",
                (Some(_), Some(w)) if w.4 => "uses sorry",
                _ => "is of another kind or place",
            };
            out.push(Finding {
                cause: Cause::Face,
                file: Some(file.into()),
                what: short.into(),
                message: format!("a declaration nobody edited {what}"),
                numbers: None,
                blame: if hit.is_empty() { Blame::Unknown } else { Blame::Edits(hit) },
            });
        }
        Ok(out)
    }

    fn check_costs(&self, run: &Run, on: &[usize]) -> Vec<Finding> {
        let mut out = vec![];
        for (m, file) in self.tree.modules() {
            let (Some(old), new) = (self.costs.get(&m), self.tree.cost(&m)) else { continue };
            if old.when == new.when || old.cpu == 0. {
                continue; // not compiled again, or never measured
            }
            let mine: Vec<usize> = on.iter().copied().filter(|&i| run.edits[i].file == file && !run.edits[i].within.is_empty()).collect();
            // An edit with a mark can change what a proof below it does, although nobody edited that proof.
            let far = || on.iter().any(|&i| !run.edits[i].mark.is_empty() && (run.edits[i].file == file || self.tree.above(&file).is_ok_and(|a| a.contains(&run.edits[i].file))));
            let blame = |hit: Vec<usize>| if !hit.is_empty() { Blame::Edits(hit) } else if far() { Blame::Unknown } else { Blame::Nobody };
            let found = |cause, what: &str, unit, numbers, blame| Finding {
                cause, file: Some(file.clone()), what: what.into(), message: format!("{unit}, before and after"), numbers: Some(numbers), blame,
            };
            if self.settings.limit("seconds").passed(old.cpu, new.cpu) {
                let own = on.iter().copied().filter(|&i| run.edits[i].file == file).collect();
                out.push(found(Cause::Slower, &file, "processor seconds of the file", (old.cpu, new.cpu), blame(own)));
            }
            if let (Some(_), Some(hb)) = (&old.hb, &new.hb) {
                let mut names: BTreeSet<&str> = mine.iter().map(|&i| run.edits[i].within[0].as_str()).collect();
                names.extend(hb.keys().map(String::as_str).filter(|k| *k != "(other)" && !mine.iter().any(|&i| run.edits[i].within.iter().any(|w| ends(w, k) || ends(k, w)))));
                for n in names {
                    let numbers = (heartbeats(old, n), heartbeats(&new, n));
                    if self.settings.limit("heartbeats").passed(numbers.0, numbers.1) {
                        let hit = mine.iter().copied().filter(|&i| run.edits[i].within[0] == n).collect();
                        out.push(found(Cause::Dearer, n, "raw heartbeats of the declaration (under 1000000 is written 0)", numbers, blame(hit)));
                    }
                }
            }
        }
        out
    }
}

impl Project for Job<'_> {
    fn compile(&mut self, run: &mut Run, without: &[usize], scope: Scope) -> Res<Answer> {
        self.write(run, without)?;
        let (modules, start) = (self.tree.modules(), std::time::Instant::now());
        let (what, args) = match scope {
            Scope::Edited => ("edited-files".to_string(), [vec!["--old"], self.tree.targets()].concat()),
            Scope::All => (if without.is_empty() { format!("round-{}", run.rounds + 1) } else { "halving".into() }, self.tree.targets()),
            Scope::One(file) => {
                // or `--old` would take an earlier green result
                fs::File::options().append(true).open(self.tree.full(file))?.set_modified(std::time::SystemTime::now())?;
                let module = modules.iter().find(|x| x.1 == file).map(|x| x.0.as_str()).ok_or("a file without a module")?;
                ("halving".into(), vec!["--old", module])
            }
            Scope::Below(file) => ("halving".into(), vec![modules.iter().find(|x| x.1 == file).map(|x| x.0.as_str()).ok_or("a file without a module")?]),
        };
        let (green, text) = self.tree.build(&args, &format!("{:03}-{what}.log", run.builds))?;
        let compiled = text.matches("Built ").count();
        say(format!("{what}: {}, {compiled} files compiled, {} s", if green { "green" } else { "red" }, start.elapsed().as_secs()));
        if green && scope == Scope::All && without.is_empty() {
            measure(self.tree, &Blocks::read(self.tree)?, &format!("{} pass {} round {}", run.kind, run.pass, run.rounds + 1))?;
        }
        let failed = text.lines().filter_map(|l| modules.get(l.strip_prefix("- ")?.trim()).cloned()).collect();
        Ok(Answer { green, errors: errors(&text), failed, tail: tail(&text) })
    }

    fn blame(&self, error: &Message, edits: &[&Edit]) -> Vec<usize> {
        self.kind.blame(error, edits)
    }

    fn above(&self, file: &str) -> Res<BTreeSet<String>> {
        self.tree.above(file)
    }

    fn unwanted(&self, run: &Run) -> Res<Vec<(usize, String)>> {
        unwanted(run, self.kind, self.settings, |f| self.tree.git(&["show", &format!("{}:{f}", run.base)]))
    }

    fn check(&mut self, run: &Run, without: &[usize], only: Option<Cause>) -> Res<Vec<Finding>> {
        let (on, mut out) = (run.active(without), vec![]);
        if only.is_none_or(|c| c == Cause::Face) {
            out.extend(self.check_face(run, &on)?);
        }
        if only.is_none_or(|c| c == Cause::Axioms) {
            let now = self.tree.axioms()?;
            if now != self.axioms {
                let new: Vec<_> = now.iter().filter(|l| !self.axioms.contains(l)).cloned().collect();
                let what = "the axioms of the main statements".to_string();
                out.push(Finding { cause: Cause::Axioms, file: None, what, message: format!("now: {}", new.join(" ")), numbers: None, blame: Blame::Unknown });
            }
        }
        if only.is_none_or(|c| c >= Cause::Dearer) {
            out.extend(self.check_costs(run, &on));
        }
        Ok(out)
    }
}

/// The errors in the output of Lake: `error: FILE:LINE:COLUMN: TEXT`, with the lines after it.
fn errors(text: &str) -> Vec<Message> {
    let mut out: Vec<Message> = vec![];
    let mut inside = false;
    for line in text.lines() {
        let place = line.strip_prefix("error: ").and_then(|l| {
            let (file, rest) = l.split_once(".lean:")?;
            let mut p = rest.splitn(3, ':');
            let (line, _) = (p.next()?.parse().ok()?, p.next()?.parse::<usize>().ok()?);
            Some(Message { file: format!("{}.lean", file.trim_start_matches("./")), line, text: p.next()?.trim().into() })
        });
        let other = ["error: ", "warning: ", "info: ", "trace: ", "Some required", "✖ ", "⚠ ", "✔ ", "ℹ "].iter().any(|p| line.starts_with(p));
        match (place, out.last_mut()) {
            (Some(m), _) => {
                out.push(m);
                inside = true;
            }
            (None, Some(m)) if inside && !other => m.text += &format!("\n{line}"),
            _ => inside = false,
        }
    }
    out
}

/// What the command line says.
pub struct Order<'a> {
    /// Ask whether the names in the new texts resolve (names.rs); and write the full name where not.
    pub names: bool,
    pub cure: bool,
    pub kind: &'a str,
    pub folder: String,
    pub finds: Option<String>,
    pub limit: usize,
}

/// New edits, without those taken back in any earlier run.
pub fn find(tree: &Tree, blocks: &Blocks, order: &Order, settings: &Settings) -> Res<(Vec<Edit>, BTreeMap<String, usize>)> {
    let wanted: Wanted = match &order.finds {
        Some(f) => {
            let text = fs::read_to_string(f)?;
            let rows = text.lines().map(|l| l.split('\t').collect::<Vec<_>>()).filter(|r| r.len() > 2 && r[0] == order.kind);
            Some(rows.map(|r| (r[1].to_string(), r[2].to_string())).collect())
        }
        None => None,
    };
    let inside = if order.folder.is_empty() { String::new() } else { format!("{}/{}", tree.config.src.trim_end_matches('/'), order.folder.trim_matches('/')) };
    let (mut edits, mut left) = Kind::parse(order.kind)?.edits(tree, blocks, inside.trim_start_matches("./"), &wanted, !settings.used("marked"))?;
    let (old, all) = (record(tree).taken_back(), edits.len());
    edits.retain(|e| !old.contains(&(order.kind.to_string(), e.file.clone(), e.id.clone())));
    let back = all - edits.len();
    // a row of FILE that gave no edit
    let no = wanted.iter().flatten().filter(|w: &&(String, String)| order.kind != "simp-args" && !edits.iter().any(|e| e.file == w.0 && (e.id == w.1 || e.names.contains(&w.1)))).count();
    left.extend((no > back).then(|| ("asked for, but no edit came of it".to_string(), no - back)));
    let (edits, overlap) = disjoint(edits);
    left.extend([("taken back before".to_string(), back), ("overlap another edit (left for the next pass)".to_string(), overlap)].into_iter().filter(|x| x.1 > 0));
    Ok((edits, left))
}

fn record(tree: &Tree) -> Record {
    Record(format!("{}/record.tsv", tree.state))
}

pub fn run(tree: &Tree, order: &Order) -> Res {
    let (path, settings) = (format!("{}/run.json", tree.state), tree.profile(order.kind)?);
    let mut run: Run = if fs::exists(&path)? { store::read(&path)? } else { Run { path: path.clone(), kind: order.kind.into(), folder: order.folder.clone(), pass: 1, ..Default::default() } };
    if (run.kind.as_str(), &run.folder) != (order.kind, &order.folder) {
        return Err(format!("an unfinished run of {} is in {path}", run.kind).into());
    }
    if run.ready {
        say(format!("going on with the run in {path}"));
        let _ = fs::remove_file(tree.full(".git/index.lock")); // of a git that was killed; no other run has this folder
    } else {
        start(tree, order, &settings, &mut run)?;
    }
    while !run.edits.is_empty() {
        let job = Job {
            tree, kind: Kind::parse(order.kind)?, settings: &settings,
            face: store::read(&format!("{}/face.json", tree.state))?,
            costs: store::read(&format!("{}/costs.json", tree.state))?,
            axioms: run.extra.get("axioms").cloned().unwrap_or_default(),
        };
        if run.settled {
            job.write(&mut run, &[])?; // stopped before the commit: the texts are what the record says, whatever happened to them
        } else {
            Rounds { project: job, settings: &settings, record: &record(tree), limit: order.limit, clock: f64::INFINITY }.settle(&mut run)?;
        }
        commit(tree, &mut run)?;
        if run.rounds >= order.limit {
            break;
        }
        run.pass += 1;
        (run.ready, run.settled) = (false, false);
        run.earlier.append(&mut run.edits);
        run.noted_earlier.append(&mut run.noted);
        start(tree, order, &settings, &mut run)?;
    }
    let (made, back) = counts(&run);
    let folder = if run.folder.is_empty() { "." } else { &run.folder };
    let kept = |c: Cause| run.noted_earlier.iter().chain(&run.noted).filter(|r| r.outcome == "kept" && r.cause == c).count();
    let mut row: Vec<String> = [&run.kind, folder].map(String::from).to_vec();
    row.extend([run.pass, run.rounds, run.builds, made].map(|n| n.to_string()));
    row.extend([back, kept(Cause::Dearer).to_string(), kept(Cause::Slower).to_string()]);
    let time = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH)?.as_secs();
    row.splice(0..0, [time.to_string(), tree.git(&["rev-parse", "--short", "HEAD"])?.trim().into()]);
    store::add_row(&format!("{}/runs.tsv", tree.state), &["time", "commit", "kind", "folder", "passes", "rounds", "builds", "edits", "taken_back", "kept_dearer", "kept_slower"], &row)?;
    say(format!("done: {made} edits, {} rounds, {} builds", run.rounds, run.builds));
    store::moved(&path, &format!("{}/done-{time}-{}.json", tree.state, run.kind))
}

/// Edits made, and "4 (compile 3, dearer 1)".
fn counts(run: &Run) -> (usize, String) {
    let all: Vec<_> = run.earlier.iter().chain(&run.edits).collect();
    let of = |c: Cause| all.iter().filter(|e| e.taken_back == Some(c)).count();
    let each: Vec<_> = CAUSES.iter().filter(|c| of(c.0) > 0).map(|c| format!("{} {}", c.1, of(c.0))).collect();
    let made = all.iter().filter(|e| e.on()).count();
    (made, if each.is_empty() { "0".into() } else { format!("{} ({})", all.len() - made, each.join(", ")) })
}

/// The start of a pass: the state before it, and the edits. Nothing is written into the sources here.
fn start(tree: &Tree, order: &Order, settings: &Settings, run: &mut Run) -> Res {
    if !tree.git(&["status", "--porcelain", "-uno"])?.trim().is_empty() {
        return Err("the tree has uncommitted changes".into());
    }
    run.base = tree.git(&["rev-parse", "HEAD"])?.trim().into();
    if run.first.is_empty() {
        run.first = run.base.clone();
    }
    run.save()?;
    run.builds += 1;
    let (green, text) = tree.build(&tree.targets(), &format!("{:03}-before.log", run.builds))?;
    if !green {
        return Err(format!("the untouched tree does not build: {}", tail(&text)).into());
    }
    let blocks = Blocks::read(tree)?;
    if run.pass == 1 {
        run.extra.insert("before".into(), measure(tree, &blocks, &format!("before {}", run.kind))?);
    }
    store::write(&format!("{}/face.json", tree.state), &face(tree.facts()?))?;
    let costs: BTreeMap<String, Cost> = tree.modules().into_keys().map(|m| (m.clone(), tree.cost(&m))).collect();
    store::write(&format!("{}/costs.json", tree.state), &costs)?;
    run.extra.insert("axioms".into(), tree.axioms()?);
    (run.edits, run.left) = find(tree, &blocks, order, settings)?;
    run.ready = true;
    run.save()?;
    let files: BTreeSet<_> = run.edits.iter().map(|e| &e.file).collect();
    let known = files.iter().filter(|f| tree.modules().iter().any(|(m, p)| p == **f && costs[m].hb.is_some())).count();
    run.extra.insert("known".into(), vec![format!("{known} of {}", files.len())]);
    say(format!("pass {}: {} edits in {} files (heartbeats before known for {known}); left alone: {:?}", run.pass, run.edits.len(), files.len(), run.left));
    run.save()
}

/// One commit for all passes of the run.
fn commit(tree: &Tree, run: &mut Run) -> Res {
    let blocks = Blocks::read(tree)?;
    for r in &run.noted {
        record(tree).add(r)?;
    }
    let after = measure(tree, &blocks, &format!("{} pass {} round {}", run.kind, run.pass, run.rounds))?;
    let (made, back) = counts(run);
    let files: BTreeSet<_> = run.earlier.iter().chain(&run.edits).filter(|e| e.on()).map(|e| &e.file).collect();
    let rows = |o: &str, c: Cause| run.noted_earlier.iter().chain(&run.noted).filter(|r| r.outcome == o && r.cause == c).count();
    let list = |o: &str| format!("dearer {}, slower {}", rows(o, Cause::Dearer), rows(o, Cause::Slower));
    let marked = |back: bool, quiet: bool| run.earlier.iter().chain(&run.edits).filter(|e| !e.mark.is_empty() && (!back || !e.on()) && (!quiet || e.quiet)).count();
    let tried = if marked(false, false) == 0 { String::new() } else {
        format!("Unused @[simp] lemmas tried: {} ({} true by definition); taken back of these: {} ({}).\n", marked(false, false), marked(false, true), marked(true, false), marked(true, true))
    };
    let state = tree.state.rsplit('/').next().unwrap_or("");
    let text = format!(
        "auto: {}{}: {made} edits\n\n{made} edits in {} files; {} full builds in {} passes.\nTaken back: {back}.\n{tried}Kept although: {}.\n\
         Noted, no edit to blame: {}.\nEach of these is a row in {state}/record.tsv. Heartbeats before were known for {} edited files.\n\nChange: {}.\n",
        run.kind, if run.folder.is_empty() { String::new() } else { format!(" in {}", run.folder) }, files.len(), run.rounds, run.pass,
        list("kept"), list("noted"), run.extra.get("known").map_or("", |k| &k[0]), change(run.extra.get("before").map_or(&[], |b| b), &after)
    );
    tree.git(&["reset", "-q", "--soft", &run.first])?;
    tree.git(&["add", "-u"])?;
    if !tree.git(&["diff", "--cached", "--name-only"])?.is_empty() {
        tree.git(&["commit", "-q", "-m", &text])?;
    }
    say(format!("committed {}\n{text}", tree.git(&["log", "-1", "--format=%h"])?.trim()));
    Ok(())
}
