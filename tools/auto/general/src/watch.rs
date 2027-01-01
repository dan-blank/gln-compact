//! Is the run getting anywhere? Three things, for every loop:
//! - what was asked before is never asked again (`Search`, `Seen`);
//! - a search ends when it has cost as much as what it can still save is worth (`worth`);
//! - STATE/now.json says at any time what is being done, on which file, since when, and when something last came of it (`auto state`).
use crate::{Res, rounds::Ask, say, store};
use serde::{Deserialize, Serialize};
use std::{collections::{BTreeMap, BTreeSet, HashSet}, fs, hash::{DefaultHasher, Hash, Hasher}, path::Path, sync::Mutex, time::{SystemTime, UNIX_EPOCH}};

/// The price of a processor hour in lines: a search for a guilty edit may cost no more than what it can still save.
pub const LINES_PER_HOUR: f64 = 1000.;
/// An edit counts as so many lines at least: one that goes back though nothing is wrong with it also costs somebody a look at why.
pub const EDIT: usize = 10;
/// So long on one file, or without anything coming of it, is trouble; then again at 2, 4, 8, ... times as long.
pub const LONG: u64 = 15 * 60;
/// From so many files on a run should have `auto trip` beside it.
const MANY: usize = 1000;
/// Less free space than this (in KB) is trouble.
const DISK: u64 = 15_000_000;

/// Processor seconds that so many lines are worth.
pub fn worth(lines: usize) -> f64 {
    lines as f64 * 3600. / LINES_PER_HOUR
}

/// The guessed price of a try, or 8, 64, ... times as much if the file took at least so many times the guess. The guess rests on the text alone, so load
/// and number of jobs change nothing; the measured time counts only where the guess is wrong by far, and only in these coarse steps.
pub fn price(guess: f64, took: f64) -> f64 {
    let mut p = guess;
    while took >= 8. * p {
        p *= 8.;
    }
    p
}

pub fn hash(x: &impl Hash) -> u64 {
    let mut h = DefaultHasher::new();
    x.hash(&mut h);
    h.finish()
}

/// States a loop was in.
#[derive(Default)]
pub struct Seen(HashSet<u64>);

impl Seen {
    /// False: it was here before, so it goes round in a circle.
    pub fn first(&mut self, state: &impl Hash) -> bool {
        let new = self.0.insert(hash(state));
        if !new {
            say("going round in a circle: the same state again; this loop ends");
        }
        new
    }
}

/// A search for guilty edits, kept in a file after every try, so that a stopped run goes on where it was, with what it has spent.
#[derive(Serialize, Deserialize, Default)]
pub struct Search {
    pub file: String,
    /// What the answers rest on: the active edits and what else the texts are made from.
    pub key: u64,
    /// Processor seconds of a try: of the file alone, and with all it depends on.
    pub price: (f64, f64),
    pub spent: f64,
    /// Seconds by the clock.
    #[serde(default)]
    pub clock: f64,
    /// What the errors pointed to when it began.
    #[serde(default)]
    pub likely: Vec<usize>,
    pub known: Vec<(Ask, bool)>,
}

/// Every try of every search, one row each: STATE/tries.tsv. What a search has cost can be read from it, and no text is compiled twice.
pub struct Register(pub String);

impl Register {
    pub fn add(&self, row: &[String]) -> Res {
        store::add(&self.0, store::lines(&self.0)?, "at\ttext\tfile\thow\tout\tguessed_s\ttogether\tcpu_s_together\tclock_s_together\tanswer\tfrom\tedits", &format!("{}\t{}", time(), row.join("\t")))
    }

    /// The last answer for this text.
    pub fn get(&self, text: u64) -> Option<bool> {
        let key = format!("{text:016x}");
        fs::read_to_string(&self.0).ok()?.lines().rev().map(|l| l.split('\t').collect::<Vec<_>>()).find(|l| l.len() > 10 && l[1] == key).map(|l| l[9] == "well")
    }
}

/// What the run is doing, for people.
#[derive(Serialize, Deserialize, Default, Clone)]
pub struct Now {
    pub doing: String,
    pub file: String,
    pub since: u64,
    pub tries: usize,
    /// What came of it last, and when.
    pub progress: String,
    pub progress_at: u64,
    pub compiled: usize,
    /// Files that fail at the moment, with the first message.
    pub failing: Vec<(String, String)>,
    pub gave_up: Vec<String>,
    /// Files that failed in this run and are well in a try since something went back.
    #[serde(default)]
    pub cured: Vec<String>,
    /// Why the run ended, if it did not end well.
    #[serde(default)]
    pub ended: Option<String>,
}

static NOW: Mutex<Option<(String, Now)>> = Mutex::new(None);

fn time() -> u64 {
    SystemTime::now().duration_since(UNIX_EPOCH).map_or(0, |d| d.as_secs())
}

/// Changes the file; nothing happens before `begin`. That it cannot be written is no reason to stop a run.
fn change(f: impl FnOnce(&mut Now)) {
    if let Ok(mut now) = NOW.lock() && let Some((path, n)) = now.as_mut() {
        f(n);
        let _ = serde_json::to_vec(n).map(|t| store::rough(path, t)); // for people, and often
    }
}

/// The run whose state is in the file `run`.
pub fn begin(run: &str) {
    if let Ok(mut now) = NOW.lock() && now.is_none() {
        let path = Path::new(run).with_file_name("now.json").to_string_lossy().into_owned();
        *now = Some((path, Now { progress: "started".into(), progress_at: time(), ..Default::default() }));
    }
}

/// Something new is begun. `file`: empty for a build of many.
pub fn step(doing: &str, file: &str) {
    change(|n| {
        if (n.doing.as_str(), n.file.as_str()) != (doing, file) {
            (n.doing, n.file, n.since, n.tries) = (doing.into(), file.into(), time(), 0);
        }
    });
}

/// A pass begins.
pub fn fresh() {
    change(|n| (n.compiled, n.failing) = (0, vec![]));
}

/// The run ends without having done all: the last thing it said stays to be read.
pub fn ended(why: &str) {
    change(|n| n.ended = Some(why.into()));
}

pub fn progress(what: &str) {
    change(|n| (n.progress, n.progress_at) = (what.into(), time()));
}

pub fn tried(tries: usize) {
    change(|n| n.tries = tries);
}

/// The tool has dealt with a file that failed.
pub fn cured(file: &str) {
    change(|n| if !n.cured.iter().any(|f| f == file) { n.cured.push(file.into()) });
}

pub fn gave_up(why: &str) {
    say(format!("  {why}"));
    change(|n| {
        n.gave_up.push(why.into());
        (n.progress, n.progress_at) = ("gave up one search".into(), time());
    });
}

/// The builder is through with a file: `error` is the first message of one that fails. In a search a failure is an answer, not news.
/// `pass`: from a whole pass, which can go on beside a search.
pub fn built(file: &str, error: Option<String>, pass: bool) {
    change(|n| match error {
        Some(e) if n.file.is_empty() || pass => {
            let e: String = e.split_whitespace().collect::<Vec<_>>().join(" ").chars().take(160).collect();
            say(format!("  fails: {file}: {e}"));
            if pass { n.cured.retain(|f| f != file) }
            n.failing.push((file.into(), e));
        }
        Some(_) => {}
        None if n.file.is_empty() || pass => {
            n.compiled += 1;
            (n.progress, n.progress_at) = (format!("compiled {file}"), time());
        }
        None => {}
    });
}

/// What the builder says of itself in OUT/now.json, at least every 20 seconds (build.py, NOW). All times in seconds.
#[derive(Deserialize, Default, Clone)]
#[serde(default)]
pub struct Build {
    pub pid: u32,
    pub since: f64,
    pub at: f64,
    /// When it was last through with a file.
    pub moved: f64,
    pub of: usize,
    pub done: usize,
    pub left_files: usize,
    pub left_cpu: f64,
    /// The longest chain of files that must follow each other.
    pub chain: f64,
    pub eta: f64,
    /// Clock time over expected processor time, of the last files.
    pub stretch: f64,
    pub waiting_cpu: f64,
    /// File -> begun when, expected processor seconds.
    pub open: BTreeMap<String, (f64, f64)>,
    pub failing: Vec<Fail>,
    /// Failed files whose heads (statements without proofs) lie in their place: HEADS=1 of build.py.
    pub heads: Vec<String>,
    /// Files that are green, but only on such heads, and the processor seconds they will take again.
    pub rests: usize,
    pub rests_cpu: f64,
    pub end: Option<String>,
}

#[derive(Deserialize, Default, Clone)]
#[serde(default)]
pub struct Fail {
    pub file: String,
    pub line: usize,
    pub message: String,
    /// Files that wait for it, what they cost, and the longest chain among them.
    pub behind: usize,
    pub cpu: f64,
    pub chain: f64,
}

impl Build {
    /// What is green only because the proofs of a failed file were left out. It must never pass for a success, so every report says it.
    pub fn resting(&self) -> Option<String> {
        let first = self.heads.first()?;
        Some(format!("{} files REST ON HEADS of {} failed files ({first}{}): none of them counts, about {:.1} processor h must be compiled again", self.rests, self.heads.len(),
            if self.heads.len() > 1 { ", .." } else { "" }, self.rests_cpu / 3600.))
    }

    /// A file stays when the process that wrote it is gone, so it counts only while that process runs or if it says that it ended. Its number alone is not
    /// enough: after a restart of the machine somebody else has it, who began later. 10 minutes, or a word just written: the clock may have been set.
    pub fn runs(&self) -> bool {
        let begun = || {
            let stat = fs::read_to_string(format!("/proc/{}/stat", self.pid)).ok()?;
            let ticks: f64 = stat.rsplit_once(')')?.1.split_whitespace().nth(19)?.parse().ok()?;
            let boot: f64 = fs::read_to_string("/proc/stat").ok()?.lines().find_map(|l| l.strip_prefix("btime "))?.trim().parse().ok()?;
            Some(boot + ticks / 100.)
        };
        self.end.is_none() && begun().is_some_and(|b| b < self.since + 600. || time() as f64 - self.at < 60.)
    }
}

/// Something a person should know. `key`: told once under it.
pub struct Trouble {
    pub key: String,
    pub text: String,
}

/// What the edits near a failing place are: (state, file, line, message) -> text. The language knows.
pub type Near<'a> = &'a dyn Fn(&str, &str, usize, &str) -> String;

/// A run as a person or `watch` sees it.
pub struct Looked {
    pub name: String,
    pub now: Option<Now>,
    pub build: Option<Build>,
    pub alive: bool,
    /// Nothing unfinished is there.
    pub over: bool,
    /// Last change of what an older program leaves behind.
    last: u64,
    out: String,
    /// Processes of a builder that somebody called by himself.
    pids: Vec<u32>,
}

fn age(path: &str) -> u64 {
    fs::metadata(path).and_then(|m| m.modified()).ok().and_then(|t| t.duration_since(UNIX_EPOCH).ok()).map_or(0, |d| d.as_secs())
}

/// The builders at work on this folder, for runs that have no lock. Either may name it from where it stands.
fn builders(out: &str) -> Vec<u32> {
    let Ok(full) = fs::canonicalize(out) else { return vec![] };
    let at_work = |p: &Path| {
        let line = fs::read(p.join("cmdline")).unwrap_or_default();
        let words: Vec<_> = line.split(|b| *b == 0).filter(|w| !w.is_empty()).map(String::from_utf8_lossy).collect();
        let Ok(cwd) = fs::read_link(p.join("cwd")) else { return false };
        // X.py SRC OUT LIST: others may read OUT
        words.windows(3).any(|w| w[0].ends_with(".py") && fs::canonicalize(cwd.join(&*w[2])).is_ok_and(|w| w == full))
    };
    let pid = |p: fs::DirEntry| p.file_name().to_string_lossy().parse().ok().filter(|_| at_work(&p.path()));
    fs::read_dir("/proc").into_iter().flatten().flatten().filter_map(pid).collect()
}

/// `place`: the state folder of a run, or the OUT folder of a builder that somebody called by himself.
pub fn look(place: &str) -> Res<Looked> {
    let place = place.trim_end_matches('/');
    let name = place.rsplit('/').take(2).collect::<Vec<_>>().into_iter().rev().collect::<Vec<_>>().join("/");
    if !fs::exists(format!("{place}/config.json"))? {
        if !fs::exists(format!("{place}/times.tsv"))? {
            return Err(format!("{place}: neither the state of a run (config.json) nor the output of a builder (times.tsv)").into());
        }
        let build: Option<Build> = store::read(&format!("{place}/now.json")).ok();
        let pids = builders(place);
        let alive = !pids.is_empty() || build.as_ref().is_some_and(Build::runs);
        // over is only what says so: a builder without now.json never does
        let over = !alive && build.as_ref().is_some_and(|b| b.end.is_some());
        return Ok(Looked { name, now: None, build, alive, over, last: age(&format!("{place}/times.tsv")), out: place.into(), pids });
    }
    let config: serde_json::Value = store::read(&format!("{place}/config.json"))?;
    let out = config["direct"]["out"].as_str().unwrap_or("").to_string();
    // whoever runs holds the lock, and the system takes it back when the process ends
    let alive = fs::File::open(format!("{place}/lock")).is_ok_and(|f| f.try_lock_shared().is_err());
    let now: Option<Now> = store::read(&format!("{place}/now.json")).ok();
    let build: Option<Build> = store::read(&format!("{out}/now.json")).ok();
    let over = !alive && !fs::exists(format!("{place}/run.json"))?;
    Ok(Looked { name, now, build, alive, over, last: age(&format!("{place}/run.json")).max(age(&format!("{out}/times.tsv"))), out, pids: vec![] })
}

fn span(s: f64) -> String {
    if s < 5400. { format!("{:.0} min", s / 60.) } else { format!("{:.1} h", s / 3600.) }
}

/// How often a limit is over: 1, 2, 4, 8, ...; 0: not yet.
fn steps(age: f64, limit: f64) -> u64 {
    if age < limit { 0 } else { 1 << (age / limit).log2() as u32 }
}

impl Looked {
    /// THE definition of trouble: `auto state`, `auto watch` and so the log all use it. `long`: `LONG`, shorter only in tests.
    pub fn troubles(&self, state: &str, time: u64, long: u64, near: Near) -> Vec<Trouble> {
        let (mut out, name, t, long) = (vec![], &self.name, time as f64, long as f64);
        let mut say = |key: String, text: String| out.push(Trouble { key: format!("{name}|{key}"), text: format!("{name}: {text}") });
        // also of a builder that has ended: its end is no success. Once per failed file, and at the end
        if let Some((b, x)) = self.build.as_ref().and_then(|b| Some((b, b.resting()?))) {
            say(format!("heads|{}|{}|{}", b.since, b.heads.len(), b.end.is_some()), format!("{}{x}", if b.end.is_some() { "NOT GREEN: " } else { "" }));
        }
        // a builder somebody called by himself: a failure of its last seconds, or one it stopped for, was never seen while it ran
        let alone = self.now.is_none();
        if self.over {
            if let Some(b) = self.build.as_ref().filter(|b| alone && (!b.failing.is_empty() || b.end.as_deref() != Some("done"))) {
                let first = b.failing.first().map_or(String::new(), |f| format!("; first {}:{}: {} | {} files wait for it", f.file, f.line, f.message, f.behind));
                say(format!("end|{}", b.since), format!("NOT GREEN: the builder ended ({}) with {} failed files, {} of {} files looked at{first}", b.end.as_deref().unwrap_or(""), b.failing.len(), b.done, b.of));
            }
            return out;
        }
        let end = self.now.as_ref().and_then(|n| n.ended.clone());
        if !self.alive {
            let last = self.now.as_ref().map_or(self.last, |n| n.progress_at);
            let what = match (&self.now, &self.build) {
                (Some(n), _) => format!("while it {} {}", n.doing, n.file),
                (None, Some(b)) => format!("with {} of {} files done", b.done, b.of),
                _ => "or at its end: this version says neither what it does nor that it ended".into(),
            };
            match end {
                Some(e) => say(format!("ended|{last}"), format!("ENDED UNFINISHED: {}", e.chars().take(600).collect::<String>())),
                None => say(format!("gone|{last}"), format!("GONE without a word (killed? no memory?), {what}; the same command goes on with it")),
            }
            return out;
        }
        let empty = Build::default();
        // what a build that is over has said is in `now` as well, or was the answer of a search
        let b = self.build.as_ref().filter(|b| b.runs()).unwrap_or(&empty);
        for (f, (since, cost)) in &b.open {
            // slow is what takes far longer than it should at the present load
            let limit = long.max(4. * cost * b.stretch.clamp(1., 10.));
            let k = steps(t - since, limit);
            if k > 0 {
                say(format!("open|{f}|{since}|{k}"), format!("one file compiles for {}, {} were expected: {f}; {} files are not done, {} processor h left", span(t - since), span(cost * b.stretch.max(1.)), b.of - b.done, (b.left_cpu / 3600.).round()));
            }
        }
        // the check of the assumptions (`auto trip`) was started and is silent: then nobody checks them
        if let Ok(x) = store::read::<serde_json::Value>(&format!("{}/trip.json", self.out)) && let Some(at) = x["at"].as_f64() && at > b.since && t - at > 600. + 3. * x["seconds"].as_f64().unwrap_or(60.) {
            say(format!("trip|{at}"), format!("NOBODY CHECKS THE ASSUMPTIONS: `auto trip` gave no sign for {}", span(t - at)));
        }
        if alone && b.since > 0. {
            if b.of >= MANY && t - b.since > 900. && age(&format!("{}/trip.json", self.out)) < b.since as u64 {
                say(format!("notrip|{}", b.since), "NOBODY CHECKS THE ASSUMPTIONS: `auto trip` was not started for this run, or ended before its first look".into());
            }
            // it writes now.json at least every 20 s while it is at work; a stopped or stuck process is still a process
            let k = steps(t - b.at, long);
            if k > 0 {
                say(format!("still|{}|{k}", b.at), format!("THE BUILDER GAVE NO SIGN for {} though its process is there (stopped? disk?)", span(t - b.at)));
            }
        }
        let mut told = BTreeSet::new();
        for f in &b.failing {
            let quiet = self.now.as_ref().is_some_and(|n| !n.file.is_empty()); // in a search a failure is an answer, not news
            if !quiet {
                told.insert(&f.file);
                let near = near(state, &f.file, f.line, &f.message);
                // the same failure in the next run is news again; `auto` has its own passes and tells once
                let run = if alone { format!("|{}", b.since) } else { String::new() };
                say(format!("fails|{}|{}{run}", f.file, f.message.chars().take(60).collect::<String>()), format!("FAILS {}:{}: {} | {} files wait for it ({} processor h, chain {}){near}", f.file, f.line, f.message, f.behind, (f.cpu / 360.).round() / 10., span(f.chain)));
            }
        }
        let mut last = self.last.max(b.moved as u64);
        if let Some(n) = &self.now {
            last = n.progress_at.max(n.since).max(b.moved as u64);
            for (f, e) in n.failing.iter().filter(|x| !told.contains(&x.0)) {
                let (line, text) = e.split_once(": ").and_then(|(l, x)| Some((l.parse().ok()?, x))).unwrap_or((0, e.as_str()));
                say(format!("fails|{f}|{}", text.chars().take(60).collect::<String>()), format!("FAILS {f}:{line}: {text}{}", near(state, f, line, text)));
            }
            let k = steps(t - n.since as f64, long);
            if !n.file.is_empty() && k > 0 {
                say(format!("on|{}|{}|{k}", n.file, n.since), format!("{} {} for {}, {} tries; last: {}, {} ago", n.doing, n.file, span(t - n.since as f64), n.tries, n.progress, span(t - n.progress_at as f64)));
            }
            n.gave_up.iter().for_each(|g| say(format!("gave|{}", hash(g)), format!("GAVE UP: {}", g.chars().take(400).collect::<String>())));
        }
        // nothing at all happens, and no open file says why
        let k = steps(t - last as f64, long);
        if k > 0 && b.open.is_empty() {
            say(format!("quiet|{last}|{k}"), format!("nothing has come of it for {} ({})", span(t - last as f64), self.now.as_ref().map_or("no more is known", |n| &n.doing)));
        }
        if let Some(free) = free(if self.out.is_empty() { state } else { &self.out }).filter(|f| *f < DISK) {
            say(format!("disk|{}", free * 4 / DISK), format!("only {} GB of disk are free", free / 1_000_000));
        }
        out
    }

    fn show(&self, time: u64) -> String {
        let ago = |t: u64| span(time.saturating_sub(t) as f64);
        let mark = if self.over { "no unfinished run" } else if self.alive { "running" } else { "not running" };
        let mut out = format!("{}: {mark}", self.name);
        if let Some(x) = self.build.as_ref().and_then(Build::resting) {
            out += &format!("; {x}");
        }
        if self.over {
            return out;
        }
        match &self.now {
            Some(n) => out += &format!("\n  {} {} for {}, {} tries; last: {}, {} ago; gave up {} times", n.doing, n.file, ago(n.since), n.tries, n.progress, ago(n.progress_at), n.gave_up.len()),
            None => out += &format!("\n  last file or saved step {} ago", ago(self.last)),
        }
        if let Some(b) = self.build.as_ref().filter(|b| b.runs()) {
            out += &format!("\n  this build: {} of {} files done, {} to compile, {:.1} processor h left, longest chain {}; ends in about {}", b.done, b.of, b.left_files, b.left_cpu / 3600., span(b.chain), span(b.eta));
            if b.waiting_cpu > 0. {
                out += &format!("; without {:.1} processor h that wait for a file that fails", b.waiting_cpu / 3600.);
            }
        }
        out
    }
}

fn free(path: &str) -> Option<u64> {
    let out = std::process::Command::new("df").args(["--output=avail", "-k", path]).output().ok()?;
    String::from_utf8_lossy(&out.stdout).lines().nth(1)?.trim().parse().ok()
}

/// These places, and the folders `*/state*` with an unfinished run below the others.
fn places(folders: &[String]) -> Res<Vec<String>> {
    let mut out = vec![];
    for f in folders {
        if fs::exists(format!("{f}/config.json"))? || fs::exists(format!("{f}/times.tsv"))? {
            out.push(f.clone());
            continue;
        }
        for a in fs::read_dir(f).map_err(|e| format!("{f}: {e}"))?.flatten() {
            for b in fs::read_dir(a.path()).into_iter().flatten().flatten() {
                if b.file_name().to_string_lossy().starts_with("state") && b.path().join("run.json").exists() {
                    out.push(b.path().to_string_lossy().into_owned());
                }
            }
        }
    }
    out.sort();
    Ok(out)
}

/// `auto state`: a paragraph for every run, with its troubles.
pub fn show(folders: &[String], near: Near) -> Res {
    let states = places(folders)?;
    for s in &states {
        let x = look(s)?;
        println!("{}", x.show(time()));
        x.troubles(s, time(), LONG, near).iter().for_each(|t| println!("  ! {}", t.text));
    }
    println!("{} runs", states.len());
    Ok(())
}

/// `auto watch`: silent while all goes well; ends with one line per new trouble, or when all runs are over. `told`: the file that remembers.
/// `calm`: seconds (minutes and hours for people) that a failure may take to be cured by the run itself before it is told, and between two sums of the
/// cured ones. What is given up is told at once in any case.
pub fn watch(folders: &[String], told: &str, long: u64, calm: Option<(u64, u64)>, near: Near) -> Res {
    let states = places(folders)?;
    if states.is_empty() {
        return Err("no run there".into());
    }
    let mut seen: BTreeSet<String> = fs::read_to_string(told).unwrap_or_default().lines().map(String::from).collect();
    let (mut bad, mut pause) = (BTreeMap::<&String, usize>::new(), 1);
    // for `calm`, over several calls: `since` TAB time TAB key; `sum` TAB time TAB how many were told
    let field = |l: &str| { let mut w = l.splitn(3, '\t'); Some((w.next()?.to_string(), w.nth(1)?.to_string())) };
    let mut since: BTreeMap<(String, String), u64> = seen.iter().filter(|l| l.starts_with("since\t") || l.starts_with("sum\t")).filter_map(|l| Some((field(l)?, l.split('\t').nth(1)?.parse().ok()?))).collect();
    seen.retain(|l| !l.starts_with("since\t") && !l.starts_with("sum\t"));
    let keep = |seen: &BTreeSet<String>, since: &BTreeMap<(String, String), u64>| store::text(told, seen.iter().map(|k| format!("{k}\n")).chain(since.iter().map(|((a, k), t)| format!("{a}\t{t}\t{k}\n"))).collect::<String>());
    // that nothing runs can be the moment before it begins: it counts once the run was seen, or after a while
    let (mut ran, mut turns) = (BTreeMap::<&String, (u64, BTreeSet<u32>)>::new(), 0);
    loop {
        let (mut new, mut over) = (vec![], 0);
        for s in &states {
            match look(s) {
                Ok(mut x) => {
                    bad.remove(s);
                    if x.alive {
                        ran.entry(s).or_insert_with(|| (time(), BTreeSet::new())).1.extend(&x.pids);
                    } else if let Some((first, pids)) = ran.get(s) {
                        // the end of an earlier builder is not the end of the one that was at work here
                        if x.build.as_ref().is_some_and(|b| !pids.is_empty() && !pids.contains(&b.pid) && b.at < *first as f64) {
                            (x.over, x.build) = (false, None);
                        }
                    } else if turns <= 3 {
                        continue;
                    }
                    over += x.over as usize;
                    let mut some: Vec<Trouble> = x.troubles(s, time(), long, near).into_iter().filter(|t| !seen.contains(&t.key)).collect();
                    if let Some((wait, hour)) = calm {
                        let cured = x.now.as_ref().map(|n| n.cured.clone()).unwrap_or_default();
                        let old = since.len();
                        some.retain(|t| !t.key.contains("|fails|") || !cured.iter().any(|f| t.key.contains(&format!("|fails|{f}|"))) && *since.entry(("since".into(), t.key.clone())).or_insert_with(time) + wait <= time());
                        let at = *since.entry(("sum".into(), x.name.clone())).or_insert_with(time);
                        let fresh: Vec<String> = cured.iter().map(|f| format!("{}|cured|{f}", x.name)).filter(|k| !seen.contains(k)).collect();
                        if !fresh.is_empty() && (x.over || at + hour <= time()) {
                            new.push(Trouble { key: fresh[0].clone(), text: format!("{}: {} files failed and were cured by the run itself, {} in all; nothing to do", x.name, fresh.len(), cured.len()) });
                            seen.extend(fresh);
                            since.insert(("sum".into(), x.name.clone()), time());
                        }
                        if since.len() > old { keep(&seen, &since)?; }
                    }
                    new.extend(some);
                }
                // read while it is being made anew
                Err(e) => {
                    let n = bad.entry(s).or_default();
                    *n += 1;
                    if *n == 5 {
                        new.push(Trouble { key: format!("{s}|unread"), text: format!("{s}: cannot be read: {e}") });
                    }
                }
            }
        }
        if !new.is_empty() {
            seen.extend(new.iter().map(|t| t.key.clone()));
            keep(&seen, &since)?;
            new.iter().take(12).for_each(|t| println!("{}", t.text));
            if new.len() > 12 {
                println!("and {} more: auto state", new.len() - 12);
            }
            return Ok(());
        }
        // whoever reads this knows: these failures were told by an earlier call, and somebody has started this one since (build.py, WATCHED)
        for x in states.iter().filter_map(|s| look(s).ok()).filter(|x| x.now.is_none()) {
            if let Some(b) = x.build.filter(Build::runs) {
                let failing: Vec<_> = b.failing.iter().filter(|f| seen.iter().any(|k| k.contains(&format!("|fails|{}|", f.file)) && k.ends_with(&format!("|{}", b.since)))).map(|f| &f.file).collect();
                let _ = fs::write(format!("{}/watched.json", x.out), serde_json::json!({"at": time(), "since": b.since, "failing": failing}).to_string());
            }
        }
        if over == states.len() {
            // told before or not: runs with files on heads are not green
            let k = states.iter().filter(|s| look(s).is_ok_and(|x| x.build.is_some_and(|b| b.resting().is_some() || x.now.is_none() && (!b.failing.is_empty() || b.end.as_deref() != Some("done"))))).count();
            println!("all {over} runs are over, {}", if k > 0 { format!("{k} of them NOT GREEN (auto state)") } else { "nothing new is wrong".into() });
            return Ok(());
        }
        std::thread::sleep(std::time::Duration::from_secs(pause));
        pause = (pause * 2).min(30);
        turns += 1;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_circle_ends() {
        let (mut seen, mut turns, mut on) = (Seen::default(), 0, false);
        while seen.first(&on) {
            on = !on;
            turns += 1;
        }
        assert_eq!(turns, 2);
    }

    #[test]
    fn load_does_not_change_the_price() {
        assert_eq!([2., 10., 79.].map(|t| price(10., t)), [10.; 3]);
        assert_eq!([80., 600., 640.].map(|t| price(10., t)), [80., 80., 640.]);
    }
}
