//! Compile, take back, compile again, until a full build is green and nothing is to complain about.
use crate::{
    Res,
    edit::Edit,
    record::{Record, Row},
    say,
    settings::{Cause, Settings},
    store,
    watch::{self, Register, Search},
};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

/// Everything a run needs to go on after a kill.
#[derive(Serialize, Deserialize, Default)]
pub struct Run {
    pub path: String,
    pub kind: String,
    pub folder: String,
    /// The commit before the run, and the one before this pass: the untouched text.
    pub first: String,
    pub base: String,
    pub pass: usize,
    /// Full builds after an edit; `builds` counts all calls of the compiler.
    pub rounds: usize,
    pub builds: usize,
    /// The edits are found; from here on the text may differ from `base`.
    pub ready: bool,
    /// Green and judged; only the commit is missing.
    pub settled: bool,
    pub edits: Vec<Edit>,
    /// Those of earlier passes, already committed.
    pub earlier: Vec<Edit>,
    /// Rows for what is kept or only noticed, of this pass and of earlier ones.
    pub noted: Vec<Row>,
    pub noted_earlier: Vec<Row>,
    /// What the finder left alone: reason and number.
    pub left: BTreeMap<String, usize>,
    /// Processor seconds that searches have cost, by file (`Project::price`).
    #[serde(default)]
    pub spent: BTreeMap<String, f64>,
    /// Seconds by the clock that they have taken, by file.
    #[serde(default)]
    pub clock: BTreeMap<String, f64>,
    /// What no edit explains, by file or finding: set aside, so that the rest gets done; the run does not end green.
    #[serde(default)]
    pub aside: BTreeMap<String, String>,
    /// For the crate that uses this one.
    pub extra: BTreeMap<String, Vec<String>>,
}

impl Run {
    pub fn save(&self) -> Res {
        store::write(&self.path, self)
    }

    pub fn active(&self, without: &[usize]) -> Vec<usize> {
        (0..self.edits.len()).filter(|i| self.edits[*i].on() && !without.contains(i)).collect()
    }

    /// `which`, then the active edits that these need to be taken back as well.
    pub fn with_needs(&self, which: &[usize]) -> Vec<usize> {
        let (on, mut out, mut k) = (self.active(&[]), which.to_vec(), 0);
        while let Some(&i) = out.get(k) {
            let more: Vec<_> = on.iter().copied().filter(|j| !out.contains(j) && self.edits[i].needs.contains(&self.edits[*j].label())).collect();
            out.extend(more);
            k += 1;
        }
        out
    }
}

/// How much to compile: only what was edited, everything, or one file with what was edited below it.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Scope<'a> {
    Edited,
    All,
    One(&'a str),
    /// One file with all it depends on, edited or not: slower than `One`, for what that cannot explain.
    Below(&'a str),
}

pub struct Message {
    pub file: String,
    pub line: usize,
    pub text: String,
}

pub struct Answer {
    pub green: bool,
    pub errors: Vec<Message>,
    /// Files that failed, also those without a message.
    pub failed: Vec<String>,
    /// The end of the output, for people.
    pub tail: String,
}

/// Something wrong after a green build.
pub struct Finding {
    pub cause: Cause,
    /// None: only a full build shows it.
    pub file: Option<String>,
    pub what: String,
    pub message: String,
    pub numbers: Option<(f64, f64)>,
    pub blame: Blame,
}

pub enum Blame {
    Edits(Vec<usize>),
    /// Found by halving, if it is to be undone.
    Unknown,
    /// No edit can be the reason: a row, nothing else.
    Nobody,
}

/// What the language has to provide. `without`: active edits to leave out this time.
pub trait Project {
    fn compile(&mut self, run: &mut Run, without: &[usize], scope: Scope) -> Res<Answer>;
    /// Which of these edits an error points to.
    fn blame(&self, error: &Message, edits: &[&Edit]) -> Vec<usize>;
    /// The files whose text it changes.
    fn touches(&self, edit: &Edit) -> BTreeSet<String> {
        std::iter::once(&edit.file).chain(edit.also.iter().map(|p| &p.file)).cloned().collect()
    }
    /// The files that `file` depends on.
    fn above(&self, file: &str) -> Res<BTreeSet<String>>;
    /// Is `file` well without these edits? In this order, as many as fit at once, at least the first. True in the second place: `Scope::Below`.
    fn tries(&mut self, run: &mut Run, asked: &[(Vec<usize>, bool)], file: &str) -> Res<Vec<bool>> {
        let (off, below) = &asked[0];
        run.builds += 1;
        Ok(vec![self.compile(run, off, if *below { Scope::Below(file) } else { Scope::One(file) })?.green])
    }
    /// Processor seconds of one try, `below`: with all it depends on. Must not follow the load of the machine, or the outcome would.
    fn price(&self, _run: &Run, _file: Option<&str>, _below: bool) -> f64 {
        1.
    }
    /// What the texts are made from besides the edits.
    fn state(&self) -> u64 {
        0
    }
    /// The edits that the errors of this file point to, the most suspect first.
    fn likely(&self, _run: &Run, _file: &str) -> Vec<usize> {
        vec![]
    }
    /// The edits that rest on one that went back: they are tried first, all at once.
    fn followers(&self, _run: &Run) -> Vec<usize> {
        vec![]
    }
    /// A pass still goes on beside the search, so a file can be tried again at once.
    fn beside(&self) -> bool {
        false
    }
    /// Since the last call: processor seconds of tries, and seconds in which a try waited for something else.
    fn took(&mut self) -> (f64, f64) {
        (0., 0.)
    }
    /// How many tries of this file fit at once.
    fn room(&self, _file: &str) -> usize {
        1
    }
    /// The edits that the profile does not want, seen without a compile, and why.
    fn unwanted(&self, _run: &Run) -> Res<Vec<(usize, String)>> {
        Ok(vec![])
    }
    /// What is wrong after a green build; `only`: look for this cause alone.
    fn check(&mut self, run: &Run, without: &[usize], only: Option<Cause>) -> Res<Vec<Finding>>;
}

pub struct Rounds<'a, P> {
    pub project: P,
    pub settings: &'a Settings,
    pub record: &'a Record,
    pub limit: usize,
    /// So many seconds by the clock for the searches in one file; then the smallest part goes back without which it is known to be well.
    pub clock: f64,
}

/// So many of the likely edits are tried alone, before the halves.
const LIKELY: usize = 3;

impl<P: Project> Rounds<'_, P> {
    /// Returns when a full build is green and every finding is dealt with. It ends: every turn switches an edit off for good or sets something aside.
    pub fn settle(&mut self, run: &mut Run) -> Res {
        watch::begin(&run.path);
        run.aside.clear(); // started again: perhaps the reason is gone
        for (i, why) in self.project.unwanted(run)? {
            self.take_back(run, &[i], Cause::Profile, &why, None)?;
        }
        loop {
            watch::step("compiles what was edited", "");
            let mut answer = self.build(run, &[], Scope::Edited)?;
            if answer.green {
                if run.rounds >= self.limit {
                    return Err(format!("missed: not settled after {} rounds; the state is kept", self.limit).into());
                }
                watch::step("compiles everything", "");
                answer = self.build(run, &[], Scope::All)?;
                run.rounds += 1;
                run.save()?;
            }
            if !answer.green {
                self.failed(run, &answer)?;
            } else if !self.judge(run)? {
                if !run.aside.is_empty() {
                    run.settled = false;
                    run.save()?;
                    return Err(format!("NOT COMMITTED: {}", aside(run)).into());
                }
                return Ok(());
            }
        }
    }

    fn build(&mut self, run: &mut Run, without: &[usize], scope: Scope) -> Res<Answer> {
        run.builds += 1;
        run.save()?;
        self.project.compile(run, &run.with_needs(without), scope)
    }

    /// The build is red: takes back at least one edit.
    fn failed(&mut self, run: &mut Run, answer: &Answer) -> Res {
        let on = run.active(&[]);
        let (before, old) = (on.len(), run.aside.len());
        let mut explained = BTreeSet::new();
        let mut asked = BTreeMap::new();
        for x in answer.errors.iter().filter(|x| !run.aside.contains_key(&x.file)).collect::<Vec<_>>() {
            let hit: Vec<_> = self.project.blame(x, &on.iter().map(|&i| &run.edits[i]).collect::<Vec<_>>()).into_iter().map(|k| on[k]).collect();
            self.take_back(run, &hit, Cause::Compile, &format!("{}:{}: {}", x.file, x.line, x.text), None)?;
            if !hit.is_empty() {
                explained.insert(&x.file);
            }
        }
        // While the pass goes on, a file whose errors named their edits is tried at once: the next message can name one more, or none.
        if self.project.beside() {
            for file in explained.clone() {
                loop {
                    let again = self.build(run, &[], Scope::One(file))?;
                    if again.green {
                        break;
                    }
                    let on = run.active(&[]);
                    let hits = again.errors.iter().map(|x| (x, self.project.blame(x, &on.iter().map(|&i| &run.edits[i]).collect::<Vec<_>>()))).filter(|h| !h.1.is_empty()).collect::<Vec<_>>();
                    if hits.is_empty() {
                        explained.remove(file);
                        asked.insert(file.clone(), on.len());
                        break;
                    }
                    for (x, hit) in hits {
                        self.take_back(run, &hit.into_iter().map(|k| on[k]).collect::<Vec<_>>(), Cause::Compile, &format!("{}:{}: {}", x.file, x.line, x.text), None)?;
                    }
                }
            }
        }
        let files: BTreeSet<_> = answer.errors.iter().map(|x| &x.file).chain(&answer.failed).collect();
        if files.is_empty() {
            return Err(format!("the build fails outside the edited project: {}", answer.tail).into());
        }
        // Nothing to go by: halving, for one file at a time, unless what went back before has cured it.
        for file in files.difference(&explained) {
            if run.aside.contains_key(*file) {
                continue;
            }
            let left = run.active(&[]).len();
            if left < before && asked.get(*file) != Some(&left) && self.build(run, &[], Scope::One(file))?.green {
                continue;
            }
            let text = answer.errors.iter().find(|x| x.file == **file).map_or("no message", |x| &x.text);
            let Some((hit, how)) = self.search(run, Some(file), None)? else {
                let why = format!("{file} fails with no edit in as well: {text}");
                watch::gave_up(&format!("set aside: {why}"));
                run.aside.insert(file.to_string(), why);
                continue;
            };
            if hit.is_empty() {
                run.aside.insert(file.to_string(), format!("{how}, {file}: {text}"));
                continue;
            }
            self.take_back(run, &hit, Cause::Compile, &format!("{how}, {file}: {text}"), None)?;
        }
        files.iter().filter(|f| !run.aside.contains_key(**f)).for_each(|f| watch::cured(f));
        if run.active(&[]).len() == before && run.aside.len() == old {
            run.save()?;
            return Err(format!("NOT GREEN, the build is red and no edit explains it: {}; what stands above was not compiled: {}", aside(run), answer.tail).into());
        }
        Ok(())
    }

    /// The build is green: deals with what is wrong all the same. True if something was taken back.
    fn judge(&mut self, run: &mut Run) -> Res<bool> {
        let found = self.project.check(run, &[], None)?;
        let (mut again, mut noted, kind, round) = (false, vec![], run.kind.clone(), run.rounds);
        for f in &found {
            let mut note = |outcome: &str, file: &str, what: &str, message: String| {
                noted.push(Row {
                    outcome: outcome.into(),
                    cause: f.cause,
                    kind: kind.clone(),
                    file: file.into(),
                    what: what.into(),
                    round,
                    numbers: f.numbers,
                    message,
                })
            };
            let file = f.file.as_deref();
            match &f.blame {
                Blame::Nobody => note("noted", file.unwrap_or(""), &f.what, f.message.clone()),
                Blame::Edits(hit) if self.settings.keeps(f.cause) => {
                    hit.iter().map(|&i| &run.edits[i]).for_each(|e| note("kept", &e.file, &e.id, e.marked(&f.message)))
                }
                Blame::Unknown if self.settings.keeps(f.cause) => note("kept", file.unwrap_or(""), &f.what, f.message.clone()),
                Blame::Edits(hit) => {
                    self.take_back(run, hit, f.cause, &format!("{}: {}", f.what, f.message), f.numbers)?;
                    again = true;
                }
                Blame::Unknown if run.aside.contains_key(&format!("{} {}", f.cause.name(), f.what)) => {}
                Blame::Unknown if again => {} // the next build shows whether it is still there
                Blame::Unknown => {
                    let Some((hit, how)) = self.search(run, file, Some(f))? else {
                        if f.cause >= Cause::Dearer {
                            note("noted", file.unwrap_or(""), &f.what, f.message.clone()); // no edit is the reason
                            continue;
                        }
                        let why = format!("{}: no edit explains it: {}: {}", f.cause.name(), f.what, f.message);
                        watch::gave_up(&format!("set aside: {why}"));
                        run.aside.insert(format!("{} {}", f.cause.name(), f.what), why);
                        continue;
                    };
                    if hit.is_empty() {
                        run.aside.insert(format!("{} {}", f.cause.name(), f.what), format!("{how}, {}: {}", f.what, f.message));
                        continue;
                    }
                    self.take_back(run, &hit, f.cause, &format!("{how}, {}: {}", f.what, f.message), f.numbers)?;
                    again = true;
                }
            }
        }
        run.noted = noted;
        run.settled = !again;
        run.save()?;
        Ok(again)
    }

    /// Switches edits off for good, with a row for each.
    fn take_back(&mut self, run: &mut Run, which: &[usize], cause: Cause, message: &str, numbers: Option<(f64, f64)>) -> Res {
        for (k, i) in run.with_needs(which).into_iter().enumerate() {
            let needed = format!("needed by what is put back: {message}");
            let message = if k < which.len() { message } else { &needed };
            let e = &mut run.edits[i];
            if !e.on() {
                continue;
            }
            watch::progress(&format!("took back {}", e.id));
            say(format!("  taken back ({}): {} | {}", cause.name(), e.id, message.split_whitespace().collect::<Vec<_>>().join(" ").chars().take(140).collect::<String>()));
            e.taken_back = Some(cause);
            self.record.add(&Row {
                outcome: "taken-back".into(),
                cause,
                kind: run.kind.clone(),
                file: e.file.clone(),
                what: e.id.clone(),
                round: run.rounds,
                numbers,
                message: e.marked(message),
            })?;
        }
        run.save()
    }

    /// Lines that come back if these edits are taken back, with those that they need; at least `watch::EDIT` for each.
    fn lines(&self, run: &Run, which: &[usize]) -> usize {
        run.with_needs(which).iter().map(|&i| run.edits[i].lines.max(watch::EDIT)).sum()
    }

    /// The edits that make `file` fail (or, with a finding, that bring it about), and how that is known: first the quiet ones, then its own, then those of
    /// the files it depends on, then all of these. When the search has cost more than it can still save, the smallest part without which all is known to
    /// be well. None: it is there without them as well. The outcome does not depend on how many tries run at once: what runs ahead is only what the
    /// search can ask next, and what is counted is what it asked, at a price that does not follow the clock.
    fn search(&mut self, run: &mut Run, file: Option<&str>, finding: Option<&Finding>) -> Res<Option<(Vec<usize>, String)>> {
        let path = format!("{}.search", run.path);
        let mut s: Search = store::read(&path).unwrap_or_default();
        let name = file.unwrap_or("all files").to_string();
        let key = |this: &Self, run: &Run| {
            let on: Vec<_> = run.active(&[]).into_iter().map(|i| (run.edits[i].label(), &run.edits[i].put)).collect();
            watch::hash(&(&name, finding.map(|f| (f.cause.name(), &f.what)), &run.base, on, this.project.state()))
        };
        let old = s.key == key(self, run);
        // the errors of the first failure say it; the log can be that of a try by now
        let likely = match file { Some(_) if old => s.likely.clone(), Some(f) if finding.is_none() => self.project.likely(run, f), _ => vec![] };
        let groups: Vec<Ask> = self.groups(run, file, &likely)?.into_iter().map(|(some, scope)| (some, matches!(scope, Scope::Below(_) | Scope::All))).collect();
        let all: BTreeSet<usize> = groups.iter().flat_map(|g| g.0.iter().copied()).collect();
        // what it takes to find one edit at fault is always spent
        let least = groups.len() + 2 * all.len().next_power_of_two().ilog2() as usize;
        if !old {
            if !s.file.is_empty() {
                *run.clock.entry(s.file.clone()).or_default() += s.clock;
                *run.spent.entry(s.file).or_default() += s.spent; // stopped, and something else has changed since
            }
            s = Search { file: name.clone(), price: (self.project.price(run, file, false), self.project.price(run, file, true)), likely, ..Default::default() };
        }
        let before = run.clock.get(&name).copied().unwrap_or(0.);
        let register = Register(format!("{}/tries.tsv", run.path.rsplit_once('/').map_or(".", |x| x.0)));
        let earlier = run.spent.get(&name).copied().unwrap_or(0.);
        watch::step("looks for the edit at fault in", &name);
        let mut small = usize::MAX;
        let end = loop {
            let known: BTreeMap<Ask, bool> = s.known.iter().cloned().collect();
            let (end, asked) = replay(&groups, &known, &[]);
            // question by question, as if each had been asked alone: several answers can have come at once
            let (mut spent, mut good, mut dear) = (0., None::<(usize, &Ask)>, None);
            let done = asked.iter().take_while(|a| known.contains_key(*a)).count();
            for (k, a) in asked[..done].iter().enumerate() {
                spent += if a.1 { s.price.1 } else { s.price.0 };
                if known[a] {
                    good = [good, Some((self.lines(run, &a.0), a))].into_iter().flatten().min_by_key(|x| x.0);
                }
                let last = end.is_some() && k + 1 == done;
                if let Some((lines, a)) = good && !last && k + 1 >= least && earlier + spent >= watch::worth(lines) {
                    dear = Some((a.0.clone(), format!("gave up: {} tries, {:.0} processor seconds (guessed), more than {} edits are worth ({lines} lines, each counted as {} or more)", k + 1, earlier + spent, a.0.len(), watch::EDIT)));
                    break;
                }
            }
            s.spent = spent;
            watch::tried(done);
            if let Some((_, why)) = &dear {
                watch::gave_up(&format!("{why}: {name}"));
                break dear;
            }
            if let Some(hit) = end {
                break hit.map(|h| (h, "found by halving".to_string()));
            }
            if let Some((lines, a)) = good && lines < small {
                small = lines;
                watch::progress(&format!("without {} edits ({lines} lines) it is well", a.0.len()));
            }
            // by the clock: any answer counts, asked in turn or ahead
            let minutes = (before + s.clock) / 60.;
            if before + s.clock >= self.clock {
                let least = known.iter().filter(|x| *x.1).map(|x| (self.lines(run, &x.0.0), x.0)).min_by_key(|x| x.0);
                if let Some((lines, a)) = least {
                    let why = format!("gave up: {} tries took {minutes:.0} min, the limit; without {} edits ({lines} lines) it is well", known.len(), a.0.len());
                    watch::gave_up(&format!("{why}: {name}"));
                    break Some((a.0.clone(), why));
                }
                if before + s.clock >= 2. * self.clock {
                    let why = format!("gave up: {} tries took {minutes:.0} min, twice the limit, and none was well", known.len());
                    watch::gave_up(&format!("set aside: {why}: {name}"));
                    break Some((vec![], why));
                }
            }
            let (start, mut answers) = (std::time::Instant::now(), None);
            self.project.took();
            let (next, said) = match finding {
                None => {
                    let next = ahead(&groups, &known, self.project.room(&name).max(1));
                    let full: Vec<Ask> = next.iter().map(|a| (run.with_needs(&a.0), a.1)).collect();
                    // the same text was compiled before, in another search: its answer. Not where the next step is to say that no edit explains it.
                    let had: Vec<Option<bool>> = full.iter().map(|a| if a.1 { None } else { register.get(self.text(run, &name, a)) }).collect();
                    let open: Vec<Ask> = full.iter().zip(&had).filter(|x| x.1.is_none()).map(|x| x.0.clone()).collect();
                    let mut new = if open.is_empty() { vec![] } else { self.project.tries(run, &open, &name)? }.into_iter();
                    let said: Vec<bool> = had.iter().map(|h| h.or_else(|| new.next()).ok_or("a try has no answer")).collect::<Result<_, _>>()?;
                    answers = Some((full, had));
                    (next, said)
                }
                Some(f) => {
                    let next = ahead(&groups, &known, 1);
                    let (off, deep) = &next[0];
                    let scope = match file {
                        None => Scope::All,
                        Some(x) => if *deep { Scope::Below(x) } else { Scope::One(x) },
                    };
                    let good = self.build(run, off, scope)?.green && !self.project.check(run, &run.with_needs(off), Some(f.cause))?.iter().any(|x| x.what == f.what);
                    (next, vec![good])
                }
            };
            let (clock, (cpu, waited)) = (start.elapsed().as_secs_f64(), self.project.took());
            s.clock += (clock - waited).max(0.);
            let (full, had) = answers.unwrap_or_else(|| (next.iter().map(|a| (run.with_needs(&a.0), a.1)).collect(), vec![None; next.len()]));
            for ((a, had), good) in full.iter().zip(&had).zip(&said) {
                let ids: Vec<String> = a.0.iter().take(3).map(|&i| run.edits[i].id.split_whitespace().collect::<Vec<_>>().join(" ").chars().take(100).collect()).collect();
                let key = if finding.is_some() { "-".into() } else { format!("{:016x}", self.text(run, &name, a)) };
                let fresh = had.iter().len() == 0;
                register.add(&[key, name.clone(), if a.1 { "with all below" } else { "alone" }.into(), a.0.len().to_string(), format!("{:.0}", if a.1 { s.price.1 } else { s.price.0 }), said.len().to_string(),
                    if fresh { format!("{cpu:.0}") } else { "0".into() }, if fresh { format!("{:.0}", clock - waited) } else { "0".into() }, if *good { "well" } else { "fails" }.into(), if fresh { "compiled" } else { "known" }.into(), ids.join("; ")])?;
            }
            s.known.extend(next.into_iter().zip(said));
            s.key = key(self, run); // a try can change what the texts are made from
            store::write(&path, &s)?;
            run.save()?;
        };
        *run.clock.entry(name.clone()).or_default() += s.clock;
        *run.spent.entry(name).or_default() += s.spent;
        run.save()?;
        let _ = std::fs::remove_file(&path);
        Ok(end)
    }

    /// What a try compiles, as a number: the file and every edit that is in, wherever it stands.
    fn text(&self, run: &Run, file: &str, ask: &Ask) -> u64 {
        let on: BTreeSet<_> = run.active(&ask.0).into_iter().map(|i| (run.edits[i].label(), &run.edits[i].put)).collect();
        watch::hash(&(file, ask.1, &run.base, on, self.project.state()))
    }

    /// Who can be at fault, in the order of suspicion, and how to try them.
    fn groups<'b>(&self, run: &Run, file: Option<&'b str>, likely: &[usize]) -> Res<Vec<(Vec<usize>, Scope<'b>)>> {
        let on = run.active(&[]);
        Ok(match file {
            None => vec![(on, Scope::All)],
            Some(f) => {
                let above = self.project.above(f)?;
                let touched: BTreeMap<usize, BTreeSet<String>> = on.iter().map(|&i| (i, self.project.touches(&run.edits[i]))).collect();
                let own: Vec<_> = on.iter().copied().filter(|i| touched[i].contains(f)).collect();
                let far: Vec<_> = on.iter().copied().filter(|i| !touched[i].contains(f) && !touched[i].is_disjoint(&above)).collect();
                let both = [own.clone(), far.clone()].concat();
                let quiet = both.iter().copied().filter(|&i| run.edits[i].quiet).collect();
                let below = (both.clone(), Scope::Below(f));
                // whatever way an edit has into this file: before it is said that none is at fault, all are out
                let all = (on.len() > both.len()).then(|| (on.clone(), Scope::Below(f)));
                let first = likely.iter().copied().filter(|i| both.contains(i)).take(LIKELY).map(|i| vec![i]).collect::<Vec<_>>();
                let after: Vec<usize> = self.project.followers(run).into_iter().filter(|i| both.contains(i)).collect();
                Some(after).filter(|a| !a.is_empty()).into_iter().chain(first).chain([quiet, own, far, both]).map(|some| (some, Scope::One(f))).chain([below]).chain(all).collect()
            }
        })
    }
}

/// For a measurement: how many tries the search for `bad` takes with these likely edits, if the file is well exactly when all of `bad` are out.
pub fn tries_for<P: Project>(project: P, run: &Run, file: &str, likely: &[usize], bad: &[usize]) -> Res<usize> {
    let (settings, record) = (Settings::parse("gln", "")?, Record(String::new()));
    let rounds = Rounds { project, settings: &settings, record: &record, limit: 0, clock: 0. };
    let groups: Vec<Ask> = rounds.groups(run, Some(file), likely)?.into_iter().map(|(some, scope)| (some, matches!(scope, Scope::Below(_)))).collect();
    let mut known = BTreeMap::new();
    loop {
        let (end, asked) = replay(&groups, &known, &[]);
        if end.is_some() {
            return Ok(asked.len());
        }
        let a = asked.last().ok_or("nothing asked")?.clone();
        let out = run.with_needs(&a.0);
        let good = bad.iter().all(|b| out.contains(b));
        known.insert(a, good);
    }
}

fn aside(run: &Run) -> String {
    run.aside.values().cloned().collect::<Vec<_>>().join("; ")
}

/// What is left out, and whether everything below is compiled too.
pub type Ask = (Vec<usize>, bool);

/// The whole search with what is known, then with `assumed` for what is not. Its end, if it gets there, and what it asked for, each once; the last is open.
fn replay(groups: &[Ask], known: &BTreeMap<Ask, bool>, assumed: &[bool]) -> (Option<Option<Vec<usize>>>, Vec<Ask>) {
    let (mut asked, mut said, mut more) = (Vec::<Ask>::new(), BTreeMap::<Ask, bool>::new(), assumed.iter());
    let mut ask = |off: &[usize], deep: bool| -> Res<bool> {
        let mut a = (off.to_vec(), deep);
        a.0.sort();
        if !asked.contains(&a) {
            asked.push(a.clone());
        }
        if let Some(x) = known.get(&a).or_else(|| said.get(&a)) {
            return Ok(*x);
        }
        let x = *more.next().ok_or("open")?;
        said.insert(a, x);
        Ok(x)
    };
    let mut whole = || -> Res<Option<Vec<usize>>> {
        for (some, deep) in groups {
            if !some.is_empty() && ask(some, *deep)? {
                return culprits(some, &[], &mut |off| ask(off, *deep)).map(Some);
            }
        }
        Ok(None)
    };
    let end = whole().ok();
    (end, asked)
}

/// The next question, and up to `room` in all that can come after it, the likeliest first (as often green as so far). Slow ones only when their turn has come.
fn ahead(groups: &[Ask], known: &BTreeMap<Ask, bool>, room: usize) -> Vec<Ask> {
    let green = (known.values().filter(|x| **x).count() + 1) as f64 / (known.len() + 2) as f64;
    let (mut out, mut todo) = (Vec::<Ask>::new(), vec![(1., vec![])]);
    for _ in 0..20 * room {
        let Some(k) = (0..todo.len()).max_by(|&a, &b| f64::total_cmp(&todo[a].0, &todo[b].0)) else { break };
        let (p, path): (f64, Vec<bool>) = todo.swap_remove(k);
        let (end, asked) = replay(groups, known, &path);
        let Some(next) = asked.last().filter(|a| end.is_none() && (!a.1 || out.is_empty())) else { continue };
        if !out.contains(next) {
            out.push(next.clone());
        }
        if out.len() >= room || next.1 {
            break;
        }
        todo.push((p * green, [&path[..], &[true]].concat()));
        todo.push((p * (1. - green), [&path[..], &[false]].concat()));
    }
    out
}

/// A smallest part of `some` without which all is well, `off` being left out in any case. All is well without `off` and
/// `some`, and not without `off` alone.
pub fn culprits(some: &[usize], off: &[usize], good_without: &mut dyn FnMut(&[usize]) -> Res<bool>) -> Res<Vec<usize>> {
    if some.len() < 2 {
        return Ok(some.to_vec());
    }
    let (a, b) = some.split_at(some.len() / 2);
    if good_without(&[off, a].concat())? {
        return culprits(a, off, good_without);
    }
    if good_without(&[off, b].concat())? {
        return culprits(b, off, good_without);
    }
    let mut out = culprits(a, &[off, b].concat(), good_without)?;
    if good_without(&[off, &out].concat())? {
        return Ok(out); // `a` alone did not do because something in it needs `b`, not because `b` is at fault
    }
    let rest = culprits(b, &[off, &out].concat(), good_without)?;
    out.extend(rest);
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn halving_finds_every_culprit_and_nothing_else() {
        for bad in [vec![3], vec![0, 7], vec![1, 2, 6], (0..8).collect()] {
            let all: Vec<usize> = (0..8).collect();
            let mut tries = 0;
            let mut found = culprits(&all, &[], &mut |off| {
                tries += 1;
                Ok(bad.iter().all(|b| off.contains(b)))
            })
            .unwrap();
            found.sort();
            assert_eq!(found, bad);
            assert!(tries <= 24, "{tries}");
        }
    }

    /// As many at once as you like: the same end as one after the other; and how many turns it takes.
    #[test]
    fn ahead_changes_nothing() {
        let groups = vec![(vec![3, 5], false), ((0..112).collect::<Vec<_>>(), false)];
        for bad in [vec![3], vec![77], vec![1, 60, 100], (0..112).filter(|i| i % 3 == 0).collect::<Vec<_>>()] {
            let good = |a: &Ask| bad.iter().all(|b| a.0.contains(b));
            let mut ends = vec![];
            for room in [1, 4, 12] {
                let (mut known, mut turns) = (BTreeMap::new(), 0);
                let (end, asked) = loop {
                    let (end, asked) = replay(&groups, &known, &[]);
                    if let Some(end) = end {
                        break (end, asked.len());
                    }
                    let next = ahead(&groups, &known, room);
                    assert!(!next.is_empty() && next.len() <= room);
                    turns += 1;
                    known.extend(next.into_iter().map(|a| { let x = good(&a); (a, x) }));
                };
                println!("{} at fault, {room} at once: {turns} turns, {asked} asked, {} tried", bad.len(), known.len());
                ends.push((end, asked));
            }
            let mut found = ends[0].0.clone().unwrap();
            found.sort();
            assert_eq!(found, bad);
            assert!(ends.iter().all(|e| *e == ends[0]));
        }
    }

    /// 1 is at fault; 0, when put back, fails without 2 (a lemma whose proof uses 2 and does not show it).
    #[test]
    fn halving_leaves_out_what_only_another_edit_needs() {
        let good = |off: &[usize]| off.contains(&1) && (!off.contains(&0) || off.contains(&2));
        assert_eq!(culprits(&[0, 1, 2, 3], &[], &mut |off| Ok(good(off))).unwrap(), [1]);
    }

    /// Edit i stands in file i. 1: an error that names it. 2: breaks file 9 and nothing says so. 3: breaks nothing, but
    /// changes something else. 4 becomes dearer. All builds with 1 or 2 are red.
    struct Toy;
    impl Project for Toy {
        fn compile(&mut self, run: &mut Run, without: &[usize], scope: Scope) -> Res<Answer> {
            let on = run.active(without);
            let error = |file: &str, text: &str| Message { file: file.into(), line: 1, text: text.into() };
            let mut errors = vec![];
            if on.contains(&1) && !matches!(scope, Scope::One(_)) {
                errors.push(error("1", "names 1"));
            }
            if on.contains(&0) && !on.contains(&3) {
                errors.push(error("3", "names 0"));
            }
            if on.contains(&2) && scope != Scope::Edited {
                errors.push(error("9", "says nothing"));
            }
            Ok(Answer { green: errors.is_empty(), errors, failed: vec![], tail: String::new() })
        }
        fn blame(&self, x: &Message, edits: &[&Edit]) -> Vec<usize> {
            (0..edits.len()).filter(|&i| x.text == format!("names {}", edits[i].id)).collect()
        }
        fn above(&self, _: &str) -> Res<BTreeSet<String>> {
            Ok((0..9).map(|i| i.to_string()).collect())
        }
        fn check(&mut self, run: &Run, without: &[usize], only: Option<Cause>) -> Res<Vec<Finding>> {
            let on = run.active(without);
            let new = |cause, blame, numbers| Finding { cause, file: Some("8".into()), what: "other".into(), message: "m".into(), numbers, blame };
            let mut out = vec![];
            if on.contains(&3) {
                out.push(new(Cause::Face, Blame::Unknown, None));
            }
            if on.contains(&4) && only.is_none() {
                out.push(new(Cause::Dearer, Blame::Edits(vec![4]), Some((1., 9.))));
            }
            Ok(out)
        }
    }

    fn run(name: &str, settings: &str) -> (Res, Vec<Option<Cause>>, Run, String) {
        let dir = std::env::temp_dir().join(format!("auto-{name}-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let at = |f: &str| dir.join(f).to_str().unwrap().to_string();
        let edits = (0..6).map(|i| Edit { file: i.to_string(), id: i.to_string(), needs: if i == 3 { vec!["0\t0".into()] } else { vec![] }, ..Default::default() }).collect();
        let mut run = Run { path: at("run.json"), kind: "toy".into(), edits, ..Default::default() };
        let (settings, record) = (Settings::parse("gln", &format!("[gln]\n{settings}")).unwrap(), Record(at("record.tsv")));
        let end = Rounds { project: Toy, settings: &settings, record: &record, limit: 5, clock: 1e9 }.settle(&mut run);
        let rows = std::fs::read_to_string(at("record.tsv")).unwrap_or_default();
        let _ = std::fs::remove_dir_all(dir); // another test may write its now.json here
        (end, run.edits.iter().map(|e| e.taken_back).collect(), run, rows)
    }

    /// Edits 0..40, all in file `f`; those in `bad` break it and nothing says which. `sick`: a file that fails whatever is done. After `die` tries the
    /// program is killed.
    struct Many { bad: Vec<usize>, sick: bool, price: f64, room: usize, die: usize, tries: std::rc::Rc<std::cell::Cell<usize>>, likely: Vec<usize>, slow: u64 }
    impl Project for Many {
        fn compile(&mut self, run: &mut Run, without: &[usize], scope: Scope) -> Res<Answer> {
            let on = run.active(without);
            let mut failed = vec![];
            if self.bad.iter().any(|b| on.contains(b)) && !matches!(scope, Scope::One("sick") | Scope::Below("sick")) {
                failed.push("f".to_string());
            }
            if self.sick && !matches!(scope, Scope::One("f") | Scope::Below("f")) {
                failed.push("sick".into());
            }
            Ok(Answer { green: failed.is_empty(), errors: vec![], failed, tail: String::new() })
        }
        fn tries(&mut self, run: &mut Run, asked: &[(Vec<usize>, bool)], file: &str) -> Res<Vec<bool>> {
            std::thread::sleep(std::time::Duration::from_millis(self.slow));
            asked.iter().map(|a| {
                self.tries.set(self.tries.get() + 1);
                if self.tries.get() == self.die { Err("killed".into()) } else { Ok(self.compile(run, &a.0, Scope::One(file))?.green) }
            }).collect()
        }
        fn price(&self, _: &Run, _: Option<&str>, _: bool) -> f64 { self.price }
        fn likely(&self, _: &Run, _: &str) -> Vec<usize> { self.likely.clone() }
        fn room(&self, _: &str) -> usize { self.room }
        fn blame(&self, _: &Message, _: &[&Edit]) -> Vec<usize> { vec![] }
        fn above(&self, _: &str) -> Res<BTreeSet<String>> { Ok(BTreeSet::from(["f".into()])) }
        fn check(&mut self, _: &Run, _: &[usize], _: Option<Cause>) -> Res<Vec<Finding>> { Ok(vec![]) }
    }

    /// Runs, and once more if it was killed: how it ended, what went back, tries, the record.
    fn many(name: &str, bad: &[usize], sick: bool, price: f64, room: usize, die: usize) -> (Res, Vec<usize>, usize, String) {
        many_with(name, bad, sick, price, room, die, &[], 0, 1e9)
    }

    #[allow(clippy::too_many_arguments)]
    fn many_with(name: &str, bad: &[usize], sick: bool, price: f64, room: usize, die: usize, likely: &[usize], slow: u64, clock: f64) -> (Res, Vec<usize>, usize, String) {
        let dir = std::env::temp_dir().join(format!("auto-many-{name}-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let at = |f: &str| dir.join(f).to_str().unwrap().to_string();
        let file = if name == "elsewhere" { "z" } else { "f" }; // `z` is not above `f`
        let edits = (0..40).map(|i| Edit { file: file.into(), id: i.to_string(), lines: 2, ..Default::default() }).collect();
        let mut run = Run { path: at("run.json"), kind: "toy".into(), edits, ..Default::default() };
        let (settings, record, tries) = (Settings::parse("gln", "").unwrap(), Record(at("record.tsv")), std::rc::Rc::default());
        let go = |run: &mut Run, die| {
            let project = Many { bad: bad.to_vec(), sick, price, room, die, tries: std::rc::Rc::clone(&tries), likely: likely.to_vec(), slow };
            Rounds { project, settings: &settings, record: &record, limit: 5, clock }.settle(run)
        };
        let mut end = go(&mut run, die);
        if die > 0 {
            assert_eq!(end.unwrap_err().to_string(), "killed");
            run = store::read(&at("run.json")).unwrap();
            end = go(&mut run, 0);
        }
        let rows = std::fs::read_to_string(at("record.tsv")).unwrap_or_default();
        assert!(!std::fs::exists(at("run.json.search")).unwrap());
        let _ = std::fs::remove_dir_all(dir); // another test may write its now.json here
        (end, (0..40).filter(|i| !run.edits[*i].on()).collect(), tries.get(), rows)
    }

    #[test]
    fn a_search_ends_when_it_costs_more_than_it_saves() {
        let bad: Vec<usize> = (0..40).filter(|i| i % 2 == 0).collect();
        let (end, back, dear, rows) = many("dear", &bad, false, 100., 1, 0);
        end.unwrap();
        assert!(bad.iter().all(|b| back.contains(b)) && rows.contains("gave up: "), "{rows}");
        let (end, back, cheap, rows) = many("cheap", &bad, false, 1., 1, 0);
        end.unwrap();
        assert!(back == bad && !rows.contains("gave up: "));
        println!("{dear} tries at 100 s, {cheap} at 1 s");
        assert!(dear <= 17 && cheap > 40);
        // one at fault is found at any price
        let (end, back, ..) = many("one", &[17], false, 1e9, 1, 0);
        end.unwrap();
        assert_eq!(back, [17]);
    }

    /// After the limit the smallest part goes back without which it is known to be well, and the run ends green; twice the limit and nothing well: set aside.
    #[test]
    fn a_search_ends_by_the_clock() {
        let bad: Vec<usize> = (0..40).filter(|i| i % 2 == 0).collect();
        let (end, back, all, _) = many_with("free", &bad, false, 1., 1, 0, &[], 5, 1e9);
        end.unwrap();
        assert_eq!(back, bad);
        let (end, back, tries, rows) = many_with("clock", &bad, false, 1., 1, 0, &[], 5, 0.05);
        end.unwrap();
        println!("{all} tries without a limit, {tries} with one");
        assert!(tries <= 11 && tries < all && bad.iter().all(|b| back.contains(b)) && rows.contains("gave up: ") && rows.contains("the limit"), "{tries} {rows}");
        let (end, back, tries, _) = many_with("clock-sick", &[], true, 1., 1, 0, &[], 60, 0.01);
        let end = end.unwrap_err().to_string();
        assert!(end.contains("twice the limit, and none was well") && back.is_empty() && tries <= 3, "{tries} {end}");
    }

    #[test]
    fn likely_edits_come_first() {
        let tries = |bad: &[usize], likely: &[usize]| {
            let (end, back, tries, _) = many_with("likely", bad, false, 1., 1, 0, likely, 0, 1e9);
            end.unwrap();
            assert_eq!(back, bad);
            tries
        };
        let (none, second, wrong, two) = (tries(&[17], &[]), tries(&[17], &[3, 17, 5]), tries(&[17], &[1, 2, 3, 4]), tries(&[17, 30], &[30, 17, 5]));
        println!("one at fault: {none} tries, second likely {second}, not among them {wrong}; two, both likely: {two}");
        assert!(second == 2 && wrong == none + 3 && two <= 2 * none + 3);
    }

    #[test]
    fn neither_jobs_nor_a_stop_change_the_outcome() {
        let bad: Vec<usize> = (0..40).filter(|i| i % 3 == 0).collect();
        for price in [1., 12., 40., 100.] {
            let (_, back, tries, rows) = many("a", &bad, false, price, 1, 0);
            let (_, b, _, r) = many("b", &bad, false, price, 5, 0);
            assert_eq!((&back, &rows), (&b, &r));
            let (end, b, t, r) = many("c", &bad, false, price, 1, 9);
            end.unwrap();
            assert_eq!((back, rows, tries + 1), (b, r, t)); // the try that was killed is the only one done twice
        }
    }

    #[test]
    fn what_no_edit_explains_is_set_aside() {
        let (end, back, _, _) = many("sick", &[5], true, 1., 1, 0);
        let end = end.unwrap_err().to_string();
        assert!(end.starts_with("NOT GREEN") && end.contains("sick fails with no edit in as well"), "{end}");
        assert_eq!(back, [5]);
    }

    /// An edit in a file that the failing one does not depend on: a cure, or a piece that it changes there. Without it all is well, so it is found.
    #[test]
    fn no_edit_in_means_none_at_all() {
        let (end, back, ..) = many("elsewhere", &[17], false, 1., 1, 0);
        end.unwrap();
        assert_eq!(back, [17]);
    }

    #[test]
    fn takes_back_what_fails_and_only_that() {
        let (end, back, run, rows) = run("undo", "");
        end.unwrap();
        // 0 is needed by 3
        assert_eq!(back, [Some(Cause::Face), Some(Cause::Compile), Some(Cause::Compile), Some(Cause::Face), Some(Cause::Dearer), None]);
        assert_eq!(run.rounds, 3);
        assert_eq!(rows.lines().count(), 6);
        assert!(rows.contains("taken-back\tdearer\ttoy\t4\t4\t1\t9\t"), "{rows}");
    }

    #[test]
    fn settings_decide() {
        let (end, back, run, _) = run("keep", "heartbeats = \"show 0\"");
        end.unwrap();
        assert_eq!((back[4], run.noted.len(), run.noted[0].outcome.as_str()), (None, 1, "kept"));
        let bad = |own: &str| Settings::parse("gln", own).is_err();
        assert!(bad("[gln]\nface = \"any\"") && bad("[gln]\ncode = \"much\"") && bad("[gln]\nmoves = [\"delte\"]") && !bad("[rh]\ncode = 3") && Settings::parse("gnl", "").is_err());
        let own = Settings::parse("mine", "[mine]\nmoves = [\"delete\"]").unwrap();
        assert!(own.wants("delete").is_ok() && own.wants("merge").is_err() && !own.used("marked") && own.limit("seconds").passed(1., 1.1));
    }
}
