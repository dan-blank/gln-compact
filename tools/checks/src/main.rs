//! checks OLD NEW LIST OUT [CHECK ..]: may this deletion be compiled? OLD, NEW: the text before and after, LIST: what goes, rows FILE<tab>NAMES or FILE<tab>line N.
//! checks pick NEW WANTED OUT HOURS: which files to compile as a test (pick.rs).
//! Every check is a program that looks; this one starts them side by side, and believes none that has not looked: each must say how much it read, and that must be
//! what the texts hold (counted here). No output, a missing input, a count that is too small, an exit code that does not fit the rows: BLIND, never right.
//!   inputs  the tables are of OLD, the list names what is in it, and every file of the list is another one in NEW
//!   opens   each `open`, `export` names something that a file below declares           circle  no file imports itself, every import has its file
//!   frozen  what the main theorems reach is untouched, what stays has its old text       stay, words  nothing that stays says a name that went (two readers)
//!   state   Lean's own parser: no parse or scope error that OLD has not                   order   each file loads the others in the old order
//!   join    the tables of `export hold`: nothing that stays asks for what goes
//! One line each: check, RIGHT | FAULT | OPEN (not decided by text) | BLIND, what was read, what was said. Last line: the verdict. Exit 0 right, 1 a fault, 2 not looked, 3 no fault, but open cases.
//! Settings, all from the environment: TABLE, LIBRARY (`export`: declarations.tsv, library.tsv of OLD), DUMP (`export hold`), FACTS (`export facts`), PROJECT (folder with the
//! frozen files), BELOW (file: folders with the text of Lean and the packages, one a line), LEAN_RUN (command before State.lean, default `lean --run`), AUTO, EXPORT (the two
//! programs, default beside this folder), KNOWN (rows CHECK<tab>FILE<tab>WORD<tab>REASON: looked at once and harmless), HEAVY (command put before what needs much memory; its
//! exit 75 means no room: tried again for WAIT seconds, 300), JOBS (3 checks at once), THREADS (4, for each of opens, stay, words), STATE_JOBS (3), PART (150 files a process).
//! With CHECK only these run; the others count as they ended before in OUT, if texts, list and tables are still the same.
mod pick;
use std::{collections::{BTreeMap, HashMap, HashSet}, fs, path::{Path, PathBuf}, process::Command, sync::Mutex, time::{Duration, Instant}};

pub type Res<T = ()> = Result<T, String>;
const ALL: [&str; 9] = ["inputs", "opens", "circle", "frozen", "stay", "words", "state", "order", "join"];
#[derive(Clone, Copy, PartialEq, Debug)]
enum Is { Right, Fault, Open, Blind }
struct Row { file: String, word: String, text: String }
struct Said { read: String, rows: Vec<Row>, open: u64, text: String }

pub fn env(k: &str) -> Res<String> { std::env::var(k).ok().filter(|v| !v.is_empty()).ok_or(format!("{k} is not set")) }
pub fn or(k: &str, d: &str) -> String { env(k).unwrap_or(d.into()) }
pub fn read(p: impl AsRef<Path>) -> Res<String> { let p = p.as_ref(); fs::read(p).map(|b| String::from_utf8_lossy(&b).into_owned()).map_err(|e| format!("{}: {e}", p.display())) }
pub fn write(p: impl AsRef<Path>, t: &str) -> Res { let p = p.as_ref(); fs::write(p, t).map_err(|e| format!("{}: {e}", p.display())) }
pub fn lines(v: &[String]) -> String { v.iter().map(|l| format!("{l}\n")).collect() }
/// The number that stands right before `what`.
fn figure(t: &str, what: &str) -> Res<u64> {
    let i = t.find(what).ok_or(format!("it did not say `{}`", what.trim()))?;
    let d = t[..i].rsplit(|c: char| !c.is_ascii_digit()).next().unwrap();
    d.parse().map_err(|_| format!("no number before `{}`", what.trim()))
}
/// The Lean files of a text, sorted. A copy of our tools in it is no text of the project.
pub fn walk(root: &Path) -> Res<Vec<String>> {
    fn go(d: &Path, root: &Path, v: &mut Vec<String>) -> Res {
        for e in fs::read_dir(d).map_err(|e| format!("{}: {e}", d.display()))? {
            let p = e.map_err(|e| e.to_string())?.path(); let n = p.file_name().unwrap().to_string_lossy().into_owned();
            if p.is_dir() { if n != ".git" && n != ".lake" && !["auto", "export"].iter().all(|t| p.join(t).join("build.sh").exists()) { go(&p, root, v)? } }
            else if n.ends_with(".lean") { v.push(p.strip_prefix(root).unwrap().to_str().ok_or("a path that is no text")?.into()) }
        }
        Ok(())
    }
    let mut v = vec![]; go(root, root, &mut v)?; v.sort();
    if v.is_empty() { return Err(format!("no Lean file in {}", root.display())) }
    Ok(v)
}
/// The import lines of a file, `import all X` and `public` kept, spaces made one.
pub fn imports(t: &str) -> Vec<String> {
    let (mut v, mut deep) = (vec![], 0i32);
    for l in t.lines() {
        let l = l.trim();
        if deep > 0 || l.starts_with("/-") { deep += l.matches("/-").count() as i32 - l.matches("-/").count() as i32; continue }
        if l.is_empty() || l.starts_with("--") || l == "module" || l == "prelude" { continue }
        let w: Vec<&str> = l.split("--").next().unwrap().split_whitespace().collect();
        if !w.iter().find(|w| !matches!(**w, "public" | "private" | "meta")).is_some_and(|w| *w == "import") { break }
        v.push(w.join(" "));
    }
    v
}

struct Work { old: PathBuf, new: PathBuf, list: PathBuf, out: PathBuf, here: PathBuf, was: Vec<String>, is: Vec<String>, both: Vec<String>, fresh: Vec<String>, moved: usize }

impl Work {
    /// Runs a command, output in OUT/CHECK/NAME.out and .err. An end by a signal, no room, no start: an error. The exit code is for the caller.
    fn run(&self, check: &str, name: &str, heavy: bool, cmd: &[String]) -> Res<(i32, String, String)> {
        let mut all: Vec<String> = if heavy { or("HEAVY", "").split_whitespace().map(String::from).collect() } else { vec![] };
        let guarded = !all.is_empty(); all.extend(cmd.iter().cloned());
        let (o, e) = (self.out.join(check).join(format!("{name}.out")), self.out.join(check).join(format!("{name}.err")));
        let (start, wait) = (Instant::now(), or("WAIT", "300").parse().map_err(|_| "WAIT is no number")?);
        loop {
            let file = |p: &Path| fs::File::create(p).map_err(|e| format!("{}: {e}", p.display()));
            let s = Command::new(&all[0]).args(&all[1..]).env("JOBS", or("THREADS", "4")).stdin(std::process::Stdio::null()).stdout(file(&o)?).stderr(file(&e)?).status().map_err(|e| format!("{} did not start: {e}", all[0]))?;
            let c = s.code().ok_or(format!("{name} was ended from outside: {s}"))?;
            if !(guarded && c == 75) { return Ok((c, read(&o)?, read(&e)?)) }
            if start.elapsed() > Duration::from_secs(wait) { return Err("no room for it: not started".into()) }
            std::thread::sleep(Duration::from_secs(5));
        }
    }
    fn program(&self, var: &str, beside: &str) -> Res<String> {
        let p = env(var).map(PathBuf::from).unwrap_or(self.here.join(beside));
        if p.is_file() { Ok(p.display().to_string()) } else { Err(format!("{var}: {} is not there", p.display())) }
    }
    fn whole(&self, n: u64) -> Res<String> { if n as usize >= self.is.len() { Ok(format!("{n} files")) } else { Err(format!("it read {n} of {} files", self.is.len())) } }
    fn below(&self) -> Res<Vec<String>> {
        let v: Vec<String> = read(env("BELOW")?)?.lines().filter(|l| !l.is_empty()).map(String::from).collect();
        if v.is_empty() { return Err("BELOW is empty".into()) }
        match v.iter().find(|d| fs::read_dir(d).map_or(true, |mut r| r.next().is_none())) { Some(d) => Err(format!("BELOW: nothing in {d}")), None => Ok(v) }
    }

    fn inputs(&self) -> Res<Said> {
        let (list, table) = (read(&self.list)?, read(env("TABLE")?)?);
        for k in ["LIBRARY", "FACTS"] { let p = env(k)?; if fs::metadata(&p).map_err(|e| format!("{k} {p}: {e}"))?.len() == 0 { return Err(format!("{k} is empty")) } }
        let was: HashSet<&str> = self.was.iter().map(|f| &f[..]).collect(); let mut have: HashSet<(&str, String)> = HashSet::new(); let mut n = 0;
        for l in table.lines() {
            let c: Vec<&str> = l.splitn(8, '\t').collect(); if c.len() < 7 { return Err(format!("TABLE: no row: {l}")) }
            if !was.contains(c[1]) { return Err(format!("TABLE is of another text: {} is not in OLD", c[1])) }
            n += 1; have.insert((c[1], if c[5].is_empty() { format!("line {}", c[2]) } else { c[5].into() }));
        }
        let other: HashSet<&str> = self.both.iter().map(|f| &f[..]).collect(); let is: HashSet<&str> = self.is.iter().map(|f| &f[..]).collect();
        let (mut rows, mut k) = (vec![], 0);
        for l in list.lines() {
            let (f, w) = l.split_once('\t').ok_or(format!("LIST: no row: {l}"))?; k += 1;
            let mut tell = |t: &str| rows.push(Row { file: f.into(), word: w.into(), text: t.into() });
            if !have.contains(&(f, w.to_string())) { tell("on the list, but not in TABLE") } else if is.contains(f) && !other.contains(f) { tell("on the list, but its file is the same in NEW") }
        }
        if n == 0 || k == 0 { return Err(format!("{k} rows in LIST, {n} in TABLE")) }
        let gone = self.was.iter().filter(|f| !is.contains(&f[..])).count();
        if gone + self.both.len() + self.fresh.len() == 0 { return Err("OLD and NEW are the same text".into()) }
        Ok(Said { read: format!("{k} rows of the list, {n} of the table"), rows, open: 0, text: format!("{} files before, {} after: {gone} gone, {} changed, {} new", self.was.len(), self.is.len(), self.both.len(), self.fresh.len()) })
    }
    fn opens(&self) -> Res<Said> {
        let mut c = vec![self.program("OPENS", "target/release/opens")?, s(&self.new)]; c.extend(self.below()?);
        let (code, out, err) = self.run("opens", "opens", true, &c)?;
        let (n, below, wrong, miss) = (figure(&err, " files, ")?, figure(&err, " of packages")?, figure(&err, " wrong;")?, figure(&err, " files with an import")?);
        if below == 0 { return Err("it saw no file of the packages".into()) }
        let mut rows: Vec<Row> = out.lines().map(|l| { let (at, r) = l.split_once('\t').unwrap_or((l, "")); Row { file: at.rsplit_once(':').map_or(at, |x| x.0).into(), word: r.rsplit('\t').next().unwrap().into(), text: l.into() } }).collect();
        fits(code, rows.len(), wrong)?;
        if miss > 0 { rows.push(Row { file: "".into(), word: "".into(), text: format!("{miss} files with an import that is not there") }) }
        Ok(Said { read: format!("{}, {below} of packages", self.whole(n)?), rows, open: 0, text: format!("{} spaces asked for", figure(&err, " namespaces and ")?) })
    }
    fn circle(&self) -> Res<Said> {
        let (code, out, _) = self.run("circle", "circle", false, &["python3".into(), "-I".into(), s(&self.here.join("circle.py")), s(&self.new)])?;
        if code == 1 && out.starts_with("circle:") { return Ok(Said { read: format!("{} files", self.is.len()), rows: vec![Row { file: "".into(), word: "".into(), text: out.trim().into() }], open: 0, text: "".into() }) }
        if code != 0 { return Err(format!("exit {code}")) }
        let miss = figure(&out, " own imports without")?;
        let rows = if miss > 0 { vec![Row { file: "".into(), word: "".into(), text: format!("{miss} own imports without a file") }] } else { vec![] };
        Ok(Said { read: self.whole(figure(&out, " files, ")?)?, rows, open: 0, text: format!("{} imports", figure(&out, " imports")?) })
    }
    fn frozen(&self) -> Res<Said> {
        let t = self.out.join("frozen/rows.tsv");
        let c = ["python3".into(), "-I".into(), s(&self.here.join("frozen.py")), s(&self.old), s(&self.new), env("TABLE")?, s(&self.list), env("FACTS")?, env("PROJECT")?, s(&t)];
        let (code, out, _) = self.run("frozen", "frozen", false, &c)?;
        let rows = table(&t, |c| Some((c.get(1)?, c.get(2)?)))?; fits(code, rows.len(), figure(&out, " rows told")?)?;
        let (k, d) = (figure(&out, " constants")?, figure(&out, " declarations stay")?);
        Ok(Said { read: format!("{k} constants, {} files, {d} declarations that stay in them", figure(&out, " files compared")?), rows, open: 0, text: "".into() })
    }
    fn stay(&self) -> Res<Said> {
        let (t, all) = (self.out.join("stay/rows.tsv"), self.out.join("stay/all.txt")); write(&all, &lines(&self.is))?;
        let (code, out, _) = self.run("stay", "stay", true, &[self.program("STAY", "target/release/stay")?, s(&self.new), s(&self.old), env("TABLE")?, env("LIBRARY")?, s(&t), s(&all)])?;
        let rows = table(&t, |c| if ["ctx", "body", "import", "in-named"].contains(&&c[0][..]) { Some((c.get(1)?, c.get(3)?)) } else { None })?;
        fits(code, rows.len(), rows.len() as u64)?;
        Ok(Said { read: self.whole(figure(&out, " files; ")?)?, rows, open: 0, text: out.trim().split_once("; ").unwrap_or_default().1.into() })
    }
    fn words(&self) -> Res<Said> {
        let d = self.out.join("words");
        let (code, out, _) = self.run("words", "words", true, &[self.program("WORDS", "target/release/words")?, s(&self.new), s(&self.old), s(&self.list), env("TABLE")?, env("LIBRARY")?, s(&d)])?;
        let rows = table(&d.join("words.tsv"), |c| Some((c.get(1)?, c.get(3)?)))?; let told = out.rsplit("told: ").next().unwrap_or("").split(' ').next().unwrap_or("").parse().map_err(|_| "it did not say how many it told")?;
        fits(code, rows.len(), told)?;
        let (n, went) = (figure(&out, " files, ")?, figure(&out, " names went")?);
        if went == 0 && read(&self.list)?.lines().any(|l| !l.contains("\tline ")) { return Err("it read no name that went".into()) }
        // `words` leaves the file of the frozen statements to `frozen`
        Ok(Said { read: format!("{}, {went} names", self.whole(n + self.is.iter().any(|f| f == "Challenge.lean") as u64)?), rows, open: 0, text: "".into() })
    }
    /// Lean's own parser on every changed file, OLD beside NEW, in parts. A file counts as read when State.lean came to its end in every text.
    fn state(&self) -> Res<Said> {
        let mut both = self.both.clone();
        if both.is_empty() { both.extend(self.is.iter().find(|f| self.was.contains(f)).cloned()) }   // never nothing: then a file that is the same
        let (part, jobs) = (or("PART", "150").parse::<usize>().ok().filter(|n| *n > 0).ok_or("PART is no number")?, or("STATE_JOBS", "3").parse::<usize>().ok().filter(|n| *n > 0).ok_or("STATE_JOBS is no number")?);
        let (old, new) = (s(&self.old), s(&self.new));
        let work: Vec<(Vec<String>, Vec<String>)> = both.chunks(part).map(|p| (p.to_vec(), vec![old.clone(), new.clone()])).chain(self.fresh.chunks(part).map(|p| (p.to_vec(), vec![new.clone()]))).collect();
        let (next, said) = (Mutex::new(0), Mutex::new(vec![]));
        std::thread::scope(|sc| for _ in 0..jobs.min(work.len()) { sc.spawn(|| loop {
            let i = { let mut n = next.lock().unwrap(); *n += 1; *n - 1 }; let Some((fs, roots)) = work.get(i) else { break };
            let l = self.out.join(format!("state/{i}.txt"));
            let r = write(&l, &lines(fs)).and_then(|_| {
                let mut c: Vec<String> = or("LEAN_RUN", "lean --run").split_whitespace().map(String::from).collect();
                c.extend([s(&self.here.join("State.lean")), "-".into(), s(&l)]); c.extend(roots.iter().cloned());
                let (code, out, err) = self.run("state", &i.to_string(), true, &c)?;
                if code != 0 { return Err(format!("part {i}: exit {code}: {}", err.lines().next().unwrap_or("nothing said"))) }
                Ok(out)
            });
            said.lock().unwrap().push(r);
        }); });
        let (mut d, mut done): (HashMap<(String, String), Vec<[String; 3]>>, HashSet<(String, String)>) = Default::default();
        for t in said.into_inner().unwrap() {
            let mut key = None;
            for l in t?.lines() {
                let c: Vec<&str> = l.split('\t').collect(); let of = |p: &str| Some((c[0].strip_prefix(p)?.to_string(), c.get(1)?.to_string()));
                if let Some(k) = of("FILE ") { d.insert(k.clone(), vec![]); key = Some(k); continue }
                if let Some(k) = of("DONE ") { done.insert(k); key = None; continue }
                let Some(v) = key.as_ref().and_then(|k| d.get_mut(k)) else { continue };
                if c[0] == "BAD" && c.len() > 2 { v.push([c[2].into(), c.get(3).unwrap_or(&"").to_string(), c[1].into()]) }
                else if l.starts_with("ERROR") && !l.contains("nknown") { v.push([l.trim().into(), "".into(), "0".into()]) }   // unknown: declarations are parsed, not made
            }
        }
        let (mut rows, mut had) = (vec![], 0);
        for (fs, roots) in &work { for f in fs {
            for r in roots { if !done.contains(&(r.clone(), f.clone())) { return Err(format!("not read to its end: {f} in {r}")) } }
            let mut was: HashMap<[&str; 2], usize> = HashMap::new();
            if roots.len() == 2 { let v = &d[&(old.clone(), f.clone())]; had += v.len(); v.iter().for_each(|x| *was.entry([&x[0], &x[1]]).or_default() += 1) }
            for x in &d[&(new.clone(), f.clone())] {   // by message and text of the line: line numbers move
                match was.get_mut(&[&x[0][..], &x[1][..]]) { Some(n) if *n > 0 => *n -= 1, _ => rows.push(Row { file: f.clone(), word: x[1].clone(), text: format!("{f}\t{}\t{}\t{}", x[2], x[0], x[1]) }) }
            }
        } }
        Ok(Said { read: format!("{} files in both texts, {} new", both.len(), self.fresh.len()), rows, open: 0, text: format!("{had} errors of the parser in OLD too") })
    }
    fn order(&self) -> Res<Said> {
        let t = self.out.join("order/rows.tsv");
        let mut c = vec![self.program("AUTO", "../auto/target/release/auto")?, "reorder".into(), s(&self.old), s(&self.new), s(&t)]; c.extend(self.below()?);
        let (code, _, err) = self.run("order", "order", true, &c)?;
        if code != 0 { return Err(format!("exit {code}: {}", err.lines().last().unwrap_or("nothing said"))) }
        let other = figure(&err, " files load the others")?;
        let count: BTreeMap<&str, u64> = err.lines().filter_map(|l| { let (n, w) = l.split_once('\t')?; Some((w, n.trim().parse().ok()?)) }).collect();
        let judged: u64 = count.values().sum();
        if judged as usize != self.moved { return Err(format!("it judged {judged} files, but the import lines of {} are others", self.moved)) }
        let rows = table(&t, |c| Some((&c[0], c.get(1)?)))?;
        let unsure = count.iter().filter(|(w, _)| w.starts_with("no better") || w.starts_with("not looked")).map(|x| x.1).sum::<u64>().max(if rows.is_empty() { other } else { 0 });
        Ok(Said { read: format!("{} files, {judged} with other import lines", self.is.len()), rows, open: unsure, text: format!("{other} load in another order") })
    }
    /// The list is marked here, against OLD: a mark from elsewhere may be of another text.
    fn join(&self) -> Res<Said> {
        let (x, l, t) = (self.program("EXPORT", "../export/target/release/export")?, self.out.join("join/list.tsv"), self.out.join("join/rows.tsv"));
        fs::copy(&self.list, &l).map_err(|e| format!("{}: {e}", self.list.display()))?;
        let (c, _, e) = self.run("join", "mark", false, &[x.clone(), "mark".into(), "takes".into(), s(&l), s(&self.old)])?;
        if c != 0 { return Err(format!("export mark: exit {c}: {}", e.trim())) }
        let (c, out, e) = self.run("join", "join", true, &[x, "join".into(), env("DUMP")?, s(&t), s(&l), format!("--text={}", s(&self.old)), format!("--new={}", s(&self.new))])?;
        let end = out.lines().last().unwrap_or(""); let (Ok(n), Ok(open)) = (figure(end, " cases judged"), figure(end, " not: ")) else { return Err(format!("exit {c}: {}", e.lines().last().unwrap_or("nothing said"))) };
        let (places, go) = (figure(&out, " places, ")?, figure(&out, " of them go;")?);
        if n == 0 || go == 0 || !t.is_file() { return Err(format!("{n} cases judged, {go} places go")) }
        let rows: Vec<Row> = out.lines().filter(|l| l.starts_with("FAULT")).map(|l| Row { file: "".into(), word: "".into(), text: l.into() }).collect();
        let want = if !rows.is_empty() { 1 } else if open > 0 { 3 } else { 0 };
        if c != want { return Err(format!("exit {c} does not fit what it said: {end}")) }
        Ok(Said { read: format!("{places} places, {go} go, {n} cases judged"), rows, open, text: "".into() })
    }
    fn check(&self, c: &str) -> Res<Said> {
        let d = self.out.join(c); if d.exists() { fs::remove_dir_all(&d).map_err(|e| e.to_string())? } fs::create_dir_all(&d).map_err(|e| e.to_string())?;
        match c { "inputs" => self.inputs(), "opens" => self.opens(), "circle" => self.circle(), "frozen" => self.frozen(), "stay" => self.stay(), "words" => self.words(), "state" => self.state(), "order" => self.order(), _ => self.join() }
    }
}
fn s(p: &Path) -> String { p.display().to_string() }
/// Exit 0 without a row, exit 1 with as many as were said. All else: it did not look.
fn fits(code: i32, rows: usize, said: u64) -> Res { if (code, rows as u64) == ((said > 0) as i32, said) { Ok(()) } else { Err(format!("exit {code} with {rows} rows, {said} said")) } }
fn table(p: &Path, f: impl for<'a> Fn(&'a [String]) -> Option<(&'a String, &'a String)>) -> Res<Vec<Row>> {
    Ok(read(p)?.lines().filter_map(|l| { let c: Vec<String> = l.split('\t').map(String::from).collect(); let (a, w) = f(&c)?; Some(Row { file: a.clone(), word: w.split(' ').next().unwrap().into(), text: l.into() }) }).collect())
}

fn all(a: &[String]) -> Res<i32> {
    let full = |p: &str| fs::canonicalize(p).map_err(|e| format!("{p}: {e}"));
    let [old, new, list, out, want @ ..] = a else { return Err("checks OLD NEW LIST OUT [CHECK ..]   or: checks pick NEW WANTED OUT HOURS".into()) };
    if let Some(w) = want.iter().find(|w| !ALL.contains(&&w[..])) { return Err(format!("no check {w}: {}", ALL.join(" "))) }
    fs::create_dir_all(out).map_err(|e| format!("{out}: {e}"))?;
    let (old, new, list, out) = (full(old)?, full(new)?, full(list)?, full(out)?);
    // the texts, the sum of all that a result rests on, and what changed
    use std::hash::{DefaultHasher, Hash, Hasher};
    let (was, is, mut h) = (walk(&old)?, walk(&new)?, DefaultHasher::new()); let mut before: HashMap<&str, String> = HashMap::new();
    for f in &was { let t = read(old.join(f))?; (f, &t).hash(&mut h); before.insert(f, t); }
    let (mut both, mut fresh, mut moved) = (vec![], vec![], 0);
    for f in &is { let t = read(new.join(f))?; (f, &t).hash(&mut h); match before.get(&f[..]) { None => fresh.push(f.clone()), Some(b) if *b != t => { moved += (imports(b) != imports(&t)) as usize; both.push(f.clone()) } _ => {} } }
    drop(before); read(&list)?.hash(&mut h);
    let known = env("KNOWN").map_or(Ok(String::new()), read)?; known.hash(&mut h);
    let here = home()?;
    for p in ["TABLE", "LIBRARY", "FACTS", "BELOW", "DUMP"].iter().filter_map(|k| env(k).ok()).chain([s(&std::env::current_exe().map_err(|e| e.to_string())?), s(&here.join("State.lean")), s(&here.join("frozen.py"))]) { p.hash(&mut h); if let Ok(m) = fs::metadata(&p) { (m.len(), m.modified().ok()).hash(&mut h) } }
    let sum = format!("{:016x}", h.finish()); let past = out.join("result.tsv");
    let mut ended: BTreeMap<String, String> = read(&past).unwrap_or_default().lines().filter_map(|l| { let c: Vec<&str> = l.splitn(3, '\t').collect(); (c.len() == 3 && c[0] == sum && !want.is_empty()).then(|| (c[1].into(), c[2].into())) }).collect();
    let known: HashSet<[&str; 3]> = known.lines().filter_map(|l| { let c: Vec<&str> = l.split('\t').collect(); (c.len() > 3 && !c[3].trim().is_empty()).then(|| [c[0], c[1], c[2]]) }).collect();
    let todo: Vec<&str> = ALL.into_iter().filter(|c| want.is_empty() || want.iter().any(|w| w == c)).collect(); todo.iter().for_each(|c| _ = ended.remove(*c));
    let work = Work { old, new, list, out, here, was, is, both, fresh, moved };
    let (next, ended) = (Mutex::new(0), Mutex::new(ended)); let jobs: usize = or("JOBS", "3").parse().ok().filter(|n| *n > 0).ok_or("JOBS is no number")?;
    std::thread::scope(|sc| for _ in 0..jobs.min(todo.len()) { sc.spawn(|| loop {
        let i = { let mut n = next.lock().unwrap(); *n += 1; *n - 1 }; let Some(c) = todo.get(i) else { break };
        let (is, read, text) = match work.check(c) {
            Err(e) => (Is::Blind, "-".into(), e.replace(['\n', '\t'], " ")),
            Ok(r) => {
                let (old, new): (Vec<_>, Vec<_>) = r.rows.iter().partition(|x| known.contains(&[*c, &x.file, &x.word]));
                let _ = write(work.out.join(c).join("new.tsv"), &lines(&new.iter().map(|x| x.text.clone()).collect::<Vec<_>>()));
                let is = if !new.is_empty() { Is::Fault } else if r.open > 0 { Is::Open } else { Is::Right };
                let n = if new.is_empty() { String::new() } else { format!("{} new: {} ({c}/new.tsv); ", new.len(), new[0].text.replace('\t', " ").chars().take(160).collect::<String>()) };
                (is, r.read, format!("{n}{} known; {}{}", old.len(), if r.open > 0 { format!("{} not judged; ", r.open) } else { String::new() }, r.text))
            }
        };
        let l = format!("{}\t{read}\t{text}", format!("{is:?}").to_uppercase()); let mut e = ended.lock().unwrap(); println!("{c}\t{l}"); e.insert(c.to_string(), l);
    }); });
    let ended = ended.into_inner().unwrap(); write(&past, &ended.iter().map(|(c, l)| format!("{sum}\t{c}\t{l}\n")).collect::<String>())?;
    let of = |w: &str| ended.iter().filter(|(_, l)| l.starts_with(w)).map(|x| &x.0[..]).collect::<Vec<_>>().join(", ");
    let not: Vec<&str> = ALL.into_iter().filter(|c| !ended.contains_key(*c)).collect();
    let (blind, fault, open) = (of("BLIND"), of("FAULT"), of("OPEN")); let mut say = vec![];
    for (w, v) in [("FAULTS: ", &fault), ("NOT LOOKED: ", &blind), ("NOT RUN: ", &not.join(", ")), ("not decided by the text: ", &open)] { if !v.is_empty() { say.push(format!("{w}{v}")) } }
    let code = if !fault.is_empty() { 1 } else if !blind.is_empty() || !not.is_empty() { 2 } else if !open.is_empty() { 3 } else { 0 };
    println!("VERDICT\t{}", match code { 0 => format!("RIGHT, all {} checks", ALL.len()), 3 => format!("NO FAULT, all {} checks looked; {}", ALL.len(), say.join("; ")), _ => say.join("; ") });
    Ok(code)
}
/// The folder of this tool: above target/release.
pub fn home() -> Res<PathBuf> { let e = std::env::current_exe().map_err(|e| e.to_string())?; Ok(env("CHECKS_HOME").map(PathBuf::from).unwrap_or(e.ancestors().nth(3).ok_or("where am I?")?.into())) }

fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    std::process::exit(match if a.first().is_some_and(|w| w == "pick") { pick::pick(&a[1..]) } else { all(&a) } { Ok(c) => c, Err(e) => { eprintln!("checks: {e}"); println!("VERDICT\tNOT LOOKED: {e}"); 2 } })
}
