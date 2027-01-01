//! `auto trip`: does the running compile still do what its forecast and our theorems assume? Reads only what the builder writes anyway (OUT/times.tsv, log/, ilean/, now.json,
//! alone.tsv, build.log) and OUT/audit.tsv (audit.sh). One line per violation; with --stop the builder is ended where going on would only make results that must be made again.
use auto_general::{Res, say, store, watch::Build};
use std::{collections::{BTreeMap, HashMap, HashSet}, fs, io::{Read, Seek, SeekFrom}, os::unix::fs::MetadataExt, path::Path, time::{SystemTime, UNIX_EPOCH}};

const USAGE: &str = "auto trip SRC OUT LIST [--expect FILE] [--seconds N] [--once | --replay] [--stop]: compares the running builder with its forecast until it ends
auto trip again SRC OUT LIST: after a difference in an audit: forgets every result that was taken over, and all above it, so that the next start compiles them
TIMES: tables of times, as for build.py. Exit 0: nothing; 1: told; 3: stop";

/// What a violation calls for.
#[derive(Clone, Copy, PartialEq, PartialOrd, Debug)]
pub enum Do {
    /// What is made now stays good: a person should look.
    Tell,
    /// Results taken over from earlier are in doubt: none more, and those taken so far are compiled.
    NoReuse,
    /// What is made from now on would have to be made again.
    Stop,
}

/// First error of a log without names and numbers.
pub fn kind(message: &str) -> String {
    let (mut out, mut inside) = (String::new(), false);
    for c in message.lines().next().unwrap_or("").chars() {
        match c {
            '`' => { inside = !inside; if inside { out.push('_') } }
            _ if inside => {}
            c if c.is_ascii_digit() => if !out.ends_with('#') { out.push('#') },
            c => out.extend(c.to_lowercase()),
        }
    }
    out.chars().take(70).collect::<String>().trim().into()
}
pub fn first_error(log: &str) -> Option<&str> {
    let at = log.match_indices("error").find(|(i, _)| log[..*i].ends_with(": ") && log[i + 5..].starts_with([':', '(']))?.0;
    log[at..].split_once(": ").map(|x| x.1)
}
/// Has this kind been seen before? The words of the table may name a tactic.
fn known(message: &str, table: &[String]) -> bool {
    let m = message.lines().next().unwrap_or("").to_lowercase();
    table.iter().any(|k| m.contains(k))
}

/// `k` failures in `n` files where `rate` was forecast: is that too many? Odds of ten times the rate against the rate; over 1000 at any moment of a whole run by chance: at most
/// 1 run in 1000 (Ville), however often it is asked.
pub fn too_many(k: usize, n: usize, rate: f64) -> bool {
    k as f64 * 10f64.ln() - 9. * rate * n as f64 >= 1000f64.ln()
}

/// Imported names of this tree that the .ilean shows and the notes lack.
fn unnoted(ilean: &str, asked: &str, own: &str, ours: &HashSet<String>) -> Res<Vec<String>> {
    let noted: HashSet<&str> = asked.lines().collect();
    let v: serde_json::Value = serde_json::from_str(ilean)?;
    let mut out = vec![];
    for (key, x) in v["references"].as_object().ok_or("no references")? {
        let k: serde_json::Value = serde_json::from_str(key)?;
        let (Some(m), Some(n)) = (k["c"]["m"].as_str(), k["c"]["n"].as_str()) else { continue };
        if m != own && ours.contains(m) && x["usages"].as_array().is_some_and(|u| !u.is_empty()) && !noted.contains(n) {
            out.push(n.into());
        }
    }
    Ok(out)
}

fn module(file: &str) -> String {
    file.trim_end_matches(".lean").replace('/', ".")
}
fn imports(text: &str) -> Vec<String> {
    let word = |l: &str| {
        let mut w = l.split_whitespace().skip_while(|w| matches!(*w, "public" | "meta"));
        (w.next() == Some("import")).then(|| w.find(|x| *x != "all").map(String::from)).flatten()
    };
    text.lines().filter_map(word).collect()
}
/// What was added to a file since the last look, whole lines.
fn tail(path: &str, at: &mut u64) -> String {
    let mut s = vec![];
    if let Ok(mut f) = fs::File::open(path) && f.seek(SeekFrom::Start(*at)).is_ok() && f.read_to_end(&mut s).is_ok() {
        s.truncate(s.iter().rposition(|b| *b == b'\n').map_or(0, |i| i + 1));
        *at += s.len() as u64;
    }
    String::from_utf8_lossy(&s).into_owned()
}
fn mtime(path: impl AsRef<Path>) -> f64 {
    fs::metadata(path).map_or(0., |m| m.mtime() as f64 + m.mtime_nsec() as f64 / 1e9)
}
fn now() -> f64 {
    SystemTime::now().duration_since(UNIX_EPOCH).map_or(0., |d| d.as_secs_f64())
}

#[derive(Default)]
struct Trip {
    src: String,
    out: String,
    files: Vec<String>,
    ours: HashSet<String>,
    number: HashMap<String, f64>,
    kinds: Vec<String>,
    /// File -> expected processor seconds, and whether they were measured.
    cost: HashMap<String, (f64, bool)>,
    forecast: f64,
    at: [u64; 4],
    seen: HashMap<String, bool>,
    /// By group (guessed, measured): expected and used seconds of what is compiled.
    used: [(f64, f64); 2],
    compiled: usize,
    failed: Vec<(String, String)>,
    /// Files that fail above heads (build.py, HEADS=1) and what they say, and how many files were compiled above heads: this run was started to find such faults,
    /// so they are told and never stop it, and none of these files counts in the share of failures.
    above: Vec<(String, String)>,
    on_heads: usize,
    unlisted: BTreeMap<String, Vec<String>>,
    bare: Vec<String>,
    lacking: Vec<(String, String)>,
    looked: usize,
    twice: f64,
    replay: bool,
    alone: usize,
    held: f64,
    bytes: u64,
    audit: BTreeMap<String, (usize, Vec<String>)>,
    changed: Vec<String>,
    /// Failed files with heads in their place, and the words about what rests on them.
    heads: (usize, Option<String>),
    stats: usize,
    told: HashSet<String>,
    /// How often each check really looked at something: a check that never ran is no comfort.
    made: BTreeMap<&'static str, usize>,
}

impl Trip {
    fn n(&self, what: &str) -> f64 {
        self.number.get(what).copied().unwrap_or(0.)
    }

    fn expect(&mut self, table: &str) {
        for l in table.lines().filter(|l| !l.starts_with('#')) {
            let x: Vec<_> = l.split('\t').collect();
            match x[..] {
                ["kind", _, words] => self.kinds.push(words.to_lowercase()),
                [what, n, ..] => { n.parse().map(|n| self.number.insert(what.into(), n)).ok(); }
                _ => {}
            }
        }
    }

    fn open(src: &str, out: &str, list: &str, expect: Option<&str>, replay: bool) -> Res<Self> {
        let mut t = Trip { src: src.into(), out: out.into(), replay, ..Default::default() };
        t.expect(include_str!("../../trip.tsv"));
        if let Some(f) = expect { t.expect(&fs::read_to_string(f)?) }
        t.files = fs::read_to_string(list)?.lines().map(|l| l.trim().to_string()).filter(|l| !l.is_empty()).collect();
        t.ours = t.files.iter().map(|f| module(f)).collect();
        let mut times = HashMap::new();
        for p in std::env::var("TIMES").unwrap_or_default().split_whitespace() {
            for l in fs::read_to_string(p)?.lines() {
                let x: Vec<_> = l.split('\t').collect();
                if x.len() > 4 && x[1] != "error" && let Ok(s) = x[3].parse::<f64>() && s > 0. { times.insert(x[0].to_string(), s); }
            }
        }
        // finished or taken from the store: nothing to compile. In a replay of a run with many starts the plan of the last one says nothing.
        let plan = fs::read_to_string(format!("{out}/start.tsv")).unwrap_or_default();
        let free: HashSet<&str> = plan.lines().filter_map(|l| l.split_once('\t')).filter(|x| !replay && matches!(x.1, "finished" | "from the store")).map(|x| x.0).collect();
        for f in &t.files {
            if free.contains(f.as_str()) { continue }
            let c = match times.get(f) {
                Some(s) => (*s, true),
                None => (0.6 + 0.028 * fs::read(format!("{src}/{f}")).map_or(0., |b| b.iter().filter(|c| **c == b'\n').count() as f64), false),
            };
            t.forecast += c.0;
            t.cost.insert(f.clone(), c);
        }
        Ok(t)
    }

    fn made(&mut self, what: &'static str) {
        *self.made.entry(what).or_default() += 1;
    }

    /// One row of times.tsv.
    fn row(&mut self, l: &str, notes: bool) {
        let x: Vec<_> = l.split('\t').collect();
        let [file, how, wall, cpu, ..] = x[..] else { return };
        let (wall, cpu) = (wall.parse().unwrap_or(0.), cpu.parse().unwrap_or(0f64));
        if wall == 0. || how == "needs" { return }
        let (file, m) = (file.to_string(), module(file));
        let out = self.out.clone();
        let place = |d: &str, e: &str| format!("{out}/{d}/{m}{e}");
        self.compiled += 1;
        self.on_heads += (how == "rests") as usize;
        if how == "error" {
            let log = fs::read_to_string(place("log", ".log")).unwrap_or_default();
            if log.lines().any(|l| l.starts_with("RESTS ON HEADS of ")) {
                self.on_heads += 1;
                self.above.push((file, first_error(&log).unwrap_or("no message").to_string()));
                return;
            }
            let e = first_error(&log).unwrap_or(if log.is_empty() { "no log" } else { "no message" }).to_string();
            // looking back, the log may be that of a later compile that went well: then the kind is not known any more
            let lost = self.replay && first_error(&log).is_none();
            let same = self.unlisted.get(&kind(&e)).is_some_and(|f| f.contains(&file));
            if !lost && !same && !known(&e, &self.kinds) { self.unlisted.entry(kind(&e)).or_default().push(file.clone()) }
            self.failed.push((file, e));
            return;
        }
        if self.seen.insert(file.clone(), true).is_some() {
            self.twice += cpu;
        } else if let Some(c) = self.cost.get(&file) {
            let g = &mut self.used[c.1 as usize];
            *g = (g.0 + c.0, g.1 + cpu);
        }
        let size = |p: String| fs::metadata(p).map_or(0, |m| m.len());
        self.bytes += size(format!("{}/lib/{}.olean", self.out, m.replace('.', "/"))) + size(place("ilean", ".ilean")) + size(place("ilean", ".asks"));
        if !notes || how != "ok" { return }
        self.made("notes");
        let asked = fs::read_to_string(place("ilean", ".asked")).ok();
        // a file of import lines alone asks for nothing: whether empty notes are a fault, the .ilean says
        let empty = asked.as_deref().is_some_and(|a| a.lines().next().is_none_or(str::is_empty));
        if asked.as_deref().is_none_or(str::is_empty) { return self.bare.push(file) }
        if empty || self.looked < 300 || auto_general::watch::hash(&file) % (self.n("names") as u64).max(1) == 0 {
            self.looked += 1;
            self.made("names");
            match fs::read_to_string(place("ilean", ".ilean")).map_err(Into::into).and_then(|i| unnoted(&i, asked.as_deref().unwrap_or(""), &m, &self.ours)) {
                Ok(miss) => self.lacking.extend(miss.into_iter().map(|n| (file.clone(), n))),
                Err(e) => self.lacking.push((file, format!("the .ilean cannot be read: {e}"))),
            }
        }
    }

    /// Processor seconds of the whole run as it looks now. Each group is corrected by its own files; an hour of "as forecast" keeps the first few from deciding.
    fn outlook(&self) -> f64 {
        let mut all = [0.; 2];
        self.cost.values().for_each(|c| all[c.1 as usize] += c.0);
        (0..2).map(|g| self.used[g].1 + (all[g] - self.used[g].0).max(0.) * (self.used[g].1 + 3600.) / (self.used[g].0 + 3600.)).sum()
    }

    fn others(&mut self, replay: bool) {
        let mut at = self.at;
        self.alone += tail(&format!("{}/alone.tsv", self.out), &mut at[1]).lines().count();
        for l in tail(&format!("{}/build.log", self.out), &mut at[2]).lines() {
            if let Some(s) = l.split_once("goes on after ").and_then(|x| x.1.trim_end_matches(" s").parse::<f64>().ok()) { self.held += s }
        }
        for l in tail(&format!("{}/audit.tsv", self.out), &mut at[3]).lines() {
            if let [why, file, how, ..] = l.split('\t').collect::<Vec<_>>()[..] {
                let a = self.audit.entry(why.into()).or_default();
                a.0 += 1;
                if how != "same" { a.1.push(format!("{file} ({how})")) }
            }
        }
        self.at = at;
        let b: Build = store::read(&format!("{}/now.json", self.out)).unwrap_or_default();
        self.heads = (b.heads.len(), b.resting());
        // the text, the compiler's helpers and the builder are the ones the run began with
        if !replay && b.since > 0. {
            if self.stats % 10 == 0 {
                self.made("text");
                self.changed = self.files.iter().map(|f| format!("{}/{f}", self.src)).filter(|p| mtime(p) > b.since || !fs::exists(p).unwrap_or(true)).take(5).collect();
                let line = fs::read(format!("/proc/{}/cmdline", b.pid)).unwrap_or_default();
                if let Some(p) = line.split(|c| *c == 0).map(String::from_utf8_lossy).find(|w| w.ends_with(".py")) && let Some(d) = Path::new(&*p).parent() {
                    self.made("tools");
                    self.changed.extend(["build.py", "worker", "asked.so", "owed.py"].map(|x| d.join(x)).iter().filter(|p| mtime(p) > b.since).map(|p| p.display().to_string()));
                }
            }
            self.stats += 1;
        }
    }

    /// Everything that is not as assumed: (what, what to do, words).
    fn broken(&self, clock: f64, replay: bool, notes: bool) -> Vec<(String, Do, String)> {
        let mut v = vec![];
        let n = self.compiled;
        let some = |x: &[String]| x.iter().take(3).cloned().collect::<Vec<_>>().join(", ");
        for (k, f) in &self.unlisted {
            v.push((format!("kind|{k}|{}", f.len().min(2)), if f.len() > 1 { Do::Stop } else { Do::Tell }, format!("A NEW KIND OF FAILURE, {} files: \"{k}\": {}", f.len(), some(f))));
        }
        let n_all = n;
        let n = n - self.on_heads;
        if too_many(self.failed.len(), n, self.n("fail") / 1e5) {
            v.push(("fail".into(), Do::Stop, format!("MORE FAILURES than forecast: {} in {n} files, {:.1} were expected; last: {}: {}", self.failed.len(), self.n("fail") * n as f64 / 1e5,
                self.failed[self.failed.len() - 1].0, self.failed[self.failed.len() - 1].1.lines().next().unwrap_or(""))));
        }
        let n = n_all;
        if let Some((f, e)) = self.above.last() {
            v.push((format!("above|{}", self.above.len()), Do::Tell, format!("{} files FAIL ABOVE HEADS, no reason to stop; last: {f}: {}", self.above.len(), e.lines().next().unwrap_or(""))));
        }
        // told anew for every further failed file: what rests on heads is no result
        if let (k, Some(x)) = &self.heads { v.push((format!("heads|{k}"), Do::Tell, x.clone())) }
        if notes && !self.bare.is_empty() {
            let k = self.bare.len();
            v.push((format!("notes|{}", k >= 3), if k >= 3 { Do::Stop } else { Do::Tell }, format!("NO NOTES or empty ones for {k} of {n} files: {}", some(&self.bare))));
        }
        if let Some((f, x)) = self.lacking.first() {
            v.push(("names".into(), Do::Stop, format!("THE NOTES LACK {} names that the .ilean shows, {} files looked at: {f}: {x}", self.lacking.len(), self.looked)));
        }
        let (done, all) = (self.used[0].1 + self.used[1].1, self.outlook());
        if done > 3600. * self.n("hours_from") && n >= 200 {
            for x in [self.n("hours"), 1.5, 2.].iter().filter(|x| all > **x * self.forecast) {
                let r = |g: usize| self.used[g].1 / self.used[g].0.max(1.);
                v.push((format!("hours|{x}"), Do::Tell, format!("HOURS over {x} times the forecast: {:.0} processor hours, {:.0} were forecast; so far measured files {:.2}, guessed files {:.2} times the expected",
                    all / 3600., self.forecast / 3600., r(1), r(0))));
            }
        }
        if n >= 500 && self.alone as f64 > self.n("alone") * n as f64 {
            v.push(("alone".into(), Do::Tell, format!("{} of {n} files left the shared process and were compiled alone, {:.0}% were expected at most: alone.tsv says why", self.alone, 100. * self.n("alone"))));
        }
        if clock > 3600. && self.held > self.n("held") * clock {
            v.push(("held".into(), Do::Tell, format!("MEMORY held compiles back for {:.0} of {:.0} min", self.held / 60., clock / 60.)));
        }
        if self.twice > 3600. * self.n("twice") {
            v.push(("twice".into(), Do::Tell, format!("{:.1} processor hours went into files that were well already", self.twice / 3600.)));
        }
        if !self.changed.is_empty() {
            v.push(("changed".into(), Do::Stop, format!("CHANGED while the run goes on: {}", some(&self.changed))));
        }
        for (why, (m, bad)) in &self.audit {
            if !bad.is_empty() {
                let (d, x) = if why == "reuse" { (Do::NoReuse, "a result that was taken over") } else { (Do::Stop, "a result made with notes") };
                v.push((format!("audit|{why}"), d, format!("AUDIT: {x} is not what a fresh compile gives: {} of {m}: {}", bad.len(), some(bad))));
            }
        }
        if !replay && n >= 200 && let Some(free) = free(&self.out) {
            let left = self.cost.len().saturating_sub(self.seen.len()) as f64 * self.bytes as f64 / n as f64;
            if free - left < self.n("disk") * 1e9 {
                v.push(("disk".into(), Do::Tell, format!("DISK: {:.0} GB free, about {:.0} GB still to come", free / 1e9, left / 1e9)));
            }
        }
        v
    }

    /// Tells what is new; the gravest thing that was found.
    fn tell(&mut self, clock: f64, replay: bool, notes: bool) -> Option<Do> {
        let mut most = None;
        for (key, what, text) in self.broken(clock, replay, notes) {
            if most.is_none_or(|m| m < what) { most = Some(what) }
            if self.told.insert(key) {
                let left = (self.outlook() - self.used[0].1 - self.used[1].1).max(0.) / 3600.;
                let l = format!("TRIP {}: {text} | after {} files, {:.1} processor hours, {left:.0} left", match what { Do::Tell => "look", Do::NoReuse => "NO MORE REUSE", Do::Stop => "STOP" },
                    self.compiled, (self.used[0].1 + self.used[1].1) / 3600.);
                say(&l);
                if !replay {
                    use std::io::Write;
                    let _ = fs::OpenOptions::new().create(true).append(true).open(format!("{}/trip.log", self.out)).and_then(|mut f| writeln!(f, "{:.0}\t{l}", now()));
                }
            }
        }
        most
    }

    /// What was really looked at: silence about the rest is no good news.
    fn sum(&self, notes: bool) {
        say(format!("looked at {} compiled files, {} failed; {:.1} processor hours used, whole run {:.0}, forecast {:.0}; measured files {:.2}, guessed {:.2} times the expected", self.compiled, self.failed.len(), (self.used[0].1 + self.used[1].1) / 3600., self.outlook() / 3600., self.forecast / 3600., self.used[1].1 / self.used[1].0.max(1.), self.used[0].1 / self.used[0].0.max(1.)));
        let mut never = vec![];
        for (w, on) in [("notes", notes), ("names", notes), ("text", true), ("tools", true)] {
            match self.made.get(w) { Some(k) => say(format!("  check {w}: {k} times")), None if on => never.push(w.to_string()), _ => {} }
        }
        for (w, need) in [("control", "audit_control"), ("reuse", "audit_reuse")] {
            let k = self.audit.get(w).map_or(0, |a| a.0);
            if (k as f64) < self.n(need) { never.push(format!("audit {w} ({k} of {:.0})", self.n(need))) }
        }
        if !never.is_empty() { say(format!("  NOT CHECKED, so nothing is known of: {}", never.join(", "))) }
    }
}

fn free(path: &str) -> Option<f64> {
    let o = std::process::Command::new("df").args(["-B1", "--output=avail", path]).output().ok()?;
    String::from_utf8_lossy(&o.stdout).lines().last()?.trim().parse().ok()
}

/// All that was taken over, and all above it: with a doubt about one of them, what was compiled on top of it is in doubt too.
fn again(src: &str, out: &str, list: &str) -> Res {
    if store::read::<Build>(&format!("{out}/now.json")).is_ok_and(|b| b.runs()) { return Err("the builder is still at work here".into()) }
    let files: Vec<String> = fs::read_to_string(list)?.lines().map(String::from).collect();
    let id: HashMap<String, usize> = files.iter().enumerate().map(|(i, f)| (module(f), i)).collect();
    let mut above = vec![vec![]; files.len()];
    for (i, f) in files.iter().enumerate() {
        imports(&fs::read_to_string(format!("{src}/{f}"))?).iter().filter_map(|m| id.get(m)).for_each(|j| above[*j].push(i));
    }
    let plan = fs::read_to_string(format!("{out}/start.tsv"))?;
    let taken = plan.lines().filter_map(|l| l.split_once('\t')).filter(|x| matches!(x.1, "finished" | "from the store")).filter_map(|x| id.get(&module(x.0))).copied();
    let out_of = auto_general::unreached(taken.collect(), files.len(), |i| above[i].iter());
    let mut n = 0;
    let mut l = String::new();
    for (f, keep) in files.iter().zip(out_of) {
        if keep { continue }
        n += 1;
        l += &format!("{f}\n");
        for e in ["key", "own", "full"] { let _ = fs::remove_file(format!("{out}/log/{}.{e}", module(f))); }
    }
    auto_general::store::text(format!("{out}/again.lst"), l)?;
    println!("{n} of {} files will be compiled again: {out}/again.lst. Start the builder WITHOUT the store (STORE=).", files.len());
    Ok(())
}

pub fn command(args: &[String]) -> Res {
    let (mut plain, mut expect, mut seconds, mut flags) = (vec![], None, 60, HashSet::new());
    let mut a = args.iter();
    while let Some(x) = a.next() {
        match x.as_str() {
            "--expect" => expect = Some(a.next().ok_or(USAGE)?.clone()),
            "--seconds" => seconds = a.next().ok_or(USAGE)?.parse()?,
            "--once" | "--replay" | "--stop" | "--no-notes" => { flags.insert(x.as_str()); }
            _ if x.starts_with('-') => return Err(USAGE.into()),
            _ => plain.push(x.clone()),
        }
    }
    if let [w, src, out, list] = &plain[..] && w == "again" { return again(src, out, list) }
    let [src, out, list] = &plain[..] else { return Err(USAGE.into()) };
    let (replay, notes) = (flags.contains("--replay"), !flags.contains("--no-notes"));
    let builder = || store::read::<Build>(&format!("{out}/now.json")).unwrap_or_default();
    let once = flags.contains("--once");
    // the builder writes its plan first and then says that it is at work; an old "done" is not its end
    let mut waited = 0;
    while !replay && !once && !builder().runs() {
        if waited > 1800 { return Err("no builder began within 30 minutes: nothing was checked".into()) }
        std::thread::sleep(std::time::Duration::from_secs(seconds.min(5)));
        waited += seconds.min(5);
    }
    let mut t = Trip::open(src, out, list, expect.as_deref(), replay)?;
    say(format!("forecast: {} files to compile, {:.0} processor hours", t.cost.len(), t.forecast / 3600.));
    if replay {
        let rows = fs::read_to_string(format!("{out}/times.tsv"))?;
        for l in rows.lines() {
            t.row(l, notes);
            t.tell(0., true, notes);
        }
        t.others(true);
        t.tell(0., true, notes);
        t.sum(notes);
        return Ok(());
    }
    // a start after a stop goes on in the same times.tsv: only what this one adds counts, unless asked once
    let began = builder().since;
    if !once {
        let old: String = fs::read_to_string(format!("{out}/times.tsv")).unwrap_or_default();
        let new: Vec<_> = old.lines().filter(|l| mtime(format!("{out}/log/{}.log", module(l.split('\t').next().unwrap_or("")))) >= began).collect();
        for l in new { t.row(l, notes) }
        t.at[0] = old.len() as u64;
    }
    loop {
        let b = builder();
        let new = tail(&format!("{out}/times.tsv"), &mut t.at[0]);
        for l in new.lines() { t.row(l, notes) }
        t.others(false);
        let most = t.tell(now() - b.since, false, notes);
        auto_general::store::text(format!("{out}/trip.json"), serde_json::json!({"at": now() as u64, "seconds": seconds, "files": t.compiled, "worst": format!("{most:?}")}).to_string())?;
        if most == Some(Do::Stop) && flags.contains("--stop") && b.runs() {
            say(format!("stops the builder, process {}", b.pid));
            std::process::Command::new("kill").arg(b.pid.to_string()).status()?;
        }
        if once || most == Some(Do::Stop) && flags.contains("--stop") || !b.runs() {
            if !once && !b.runs() && b.end.is_none() { say("the builder is gone without a word") }
            t.sum(notes);
            std::process::exit(match most { None => 0, Some(Do::Stop | Do::NoReuse) => 3, _ => 1 });
        }
        std::thread::sleep(std::time::Duration::from_secs(seconds));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn kinds() {
        let log = "/a/B.lean:16:0: warning: an error: no\n/a/B.lean:41:9: error(lean.unknownIdentifier): Unknown identifier `W.x`\nNote: 3";
        let e = first_error(log).unwrap();
        assert_eq!(kind(e), "unknown identifier _");
        assert!(known(e, &["unknown identifier".into()]) && !known("(kernel) deep recursion", &["unknown identifier".into()]));
        assert_eq!(first_error("all well"), None);
    }

    /// One failure says nothing, a handful early does, eight at the end of 104,400 are the forecast.
    #[test]
    fn failures() {
        let r = 8. / 1e5;
        assert!(!too_many(1, 1, r) && !too_many(2, 100, r) && too_many(4, 500, r) && !too_many(8, 104_400, r) && !too_many(30, 104_400, r) && too_many(40, 104_400, r));
    }

    #[test]
    fn names() {
        let i = r#"{"references":{"{\"c\":{\"m\":\"A.B\",\"n\":\"A.x\"}}":{"definition":null,"usages":[[1,2,3,4]]},"{\"c\":{\"m\":\"Mathlib.C\",\"n\":\"C.y\"}}":{"definition":null,"usages":[[1,2,3,4]]}}}"#;
        let ours: HashSet<String> = ["A.B".into(), "A.C".into()].into();
        assert!(unnoted(i, "A.x\n\nA\n", "A.C", &ours).unwrap().is_empty());
        assert_eq!(unnoted(i, "A.z\n\nA\n", "A.C", &ours).unwrap(), ["A.x"]);
        assert!(unnoted("{", "", "A.C", &ours).is_err());
    }

    #[test]
    fn importing() {
        assert_eq!(imports("module\npublic import A.B\nimport all C\nmeta import D\n-- import E\ndef important := 1"), ["A.B", "C", "D"]);
    }
}
