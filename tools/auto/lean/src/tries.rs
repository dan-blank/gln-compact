//! One file, several texts at once: every try has a folder of its own with the file, all it depends on and their compiled files (hard links;
//! the builder deletes such a file before it writes a new one, and Lean writes beside it and renames).
use crate::{direct::{Compiled, Work}, listed};
use auto_general::{Res, rounds::{Run, Scope, Project}, say};
use std::{collections::{BTreeMap, BTreeSet}, fs, os::unix::fs::MetadataExt, path::Path};

/// So much memory stays free, in MB.
const SPARE: usize = 5000;

fn put(path: &str, text: &[u8]) -> Res {
    fs::create_dir_all(Path::new(path).parent().ok_or("no folder")?)?;
    auto_general::store::rough(path, text)
}

/// All compiled files of a module but its log: a `module` has several (`.olean.private`, `.olean.server`, `.ir`), and who imports it needs each of them.
fn compiled(out: &str, m: &str) -> Vec<String> {
    let of = |dir: String, start: String| fs::read_dir(format!("{out}/{dir}")).into_iter().flatten().flatten().filter_map(move |e| {
        let n = e.file_name().into_string().ok()?;
        (n.strip_prefix(&start)?.starts_with('.') && !n.ends_with(".new")).then(|| format!("{dir}/{n}"))
    });
    let (dir, name) = m.rsplit_once('.').map_or(("lib".into(), m), |x| (format!("lib/{}", x.0.replace('.', "/")), x.1));
    of(dir, name.into()).chain(["ilean", "used", "asked"].iter().map(|e| format!("ilean/{m}.{e}")).filter(|p| Path::new(&format!("{out}/{p}")).exists())).collect()
}

impl Work<'_> {
    /// `file` and all it imports with these edits out, only this: the texts that differ from before the run, and the files. An edit can bring an import.
    pub(crate) fn part(&self, run: &mut Run, off: &[usize], file: &str) -> Res<(BTreeMap<String, String>, BTreeSet<String>)> {
        let (mut part, mut todo) = (BTreeSet::new(), vec![file.trim_end_matches(".lean").replace('/', ".")]);
        loop {
            while let Some(m) = todo.pop() {
                if self.all.get(&m).is_some_and(|f| part.insert(f.clone())) {
                    todo.extend(self.old.get(&m).into_iter().flatten().cloned());
                }
            }
            let (texts, _) = self.after_in(run, off, Some(&part), |f| self.before(f))?;
            todo.extend(texts.values().flat_map(|t| listed::imports(t)).filter(|m| self.all.get(m).is_some_and(|f| !part.contains(f))));
            if todo.is_empty() {
                return Ok((texts, part));
            }
        }
    }

    /// As many as there are jobs, and as fit in memory by what the file took last time.
    pub fn free(&self, file: &str) -> usize {
        let log = fs::read(format!("{}/log/{}.log", self.direct.out, file.trim_end_matches(".lean").replace('/', "."))).unwrap_or_default();
        let took = String::from_utf8_lossy(&log).lines().rev().find_map(|l| l.strip_prefix("USAGE ")?.split(' ').nth(1)?.parse::<usize>().ok()).unwrap_or(8000);
        let free = fs::read_to_string("/proc/meminfo").ok().and_then(|t| t.lines().find_map(|l| l.strip_prefix("MemAvailable:")?.trim().split(' ').next()?.parse::<usize>().ok())).map_or(0, |k| k / 1024);
        self.direct.jobs.min(free.saturating_sub(SPARE) / took.max(1)).max(1)
    }

    pub fn try_all(&mut self, run: &mut Run, asked: &[(Vec<usize>, bool)], file: &str) -> Res<Vec<bool>> {
        // one alone, or everything below: where all other compiles go, so nothing is done twice
        if self.pass.is_none() && (asked[0].1 || asked.len() == 1) {
            run.builds += 1;
            return Ok(vec![self.compile(run, &asked[0].0, if asked[0].1 { Scope::Below(file) } else { Scope::One(file) })?.green]);
        }
        let start = std::time::Instant::now();
        let main = format!("{}/{}", self.tree.config.tree, self.tree.config.src);
        let places: Vec<String> = (0..asked.len()).map(|i| format!("{}/tries/{i}", self.tree.state)).collect();
        // what stands there from the last tries for this file stays, as far as it is still right
        let (note, mut count) = (format!("{}/tries/of", self.tree.state), [0; 4]);
        if fs::read_to_string(&note).ok().as_deref() != Some(file) {
            let _ = fs::remove_dir_all(format!("{}/tries", self.tree.state));
            put(&note, file.as_bytes())?;
        }
        let module: BTreeMap<String, String> = self.all.iter().map(|(m, f)| (f.clone(), m.clone())).collect();
        for (at, (off, _)) in places.iter().zip(asked) {
            let (texts, part) = self.part(run, off, file)?;
            count[3] += part.len();
            let (mut todo, mut seen) = (vec![module[file].clone()], BTreeSet::new());
            while let Some(m) = todo.pop() {
                let Some(f) = self.all.get(&m).filter(|_| !seen.contains(&m)) else { continue };
                let text = texts.get(f).map_or_else(|| self.before(f), |t| Ok(t.clone()))?;
                todo.extend(listed::imports(&text));
                let same = f != file && fs::read(format!("{main}/{f}")).is_ok_and(|t| t == text.as_bytes());
                let (from, to) = (&self.direct.out, format!("{at}/build"));
                let there = fs::read(format!("{at}/src/{f}")).is_ok_and(|t| t == text.as_bytes());
                if !there {
                    put(&format!("{at}/src/{f}"), text.as_bytes())?;
                    count[0] += 1;
                }
                let olean = format!("lib/{}.olean", m.replace('.', "/"));
                let inode = |out: &str| fs::metadata(format!("{out}/{olean}")).ok().map(|m| m.ino());
                let linked = same && fs::exists(format!("{from}/log/{m}.own"))?;
                // compiled here for the same text, or linked before
                if there && f != file && if linked { inode(from).is_some() && inode(from) == inode(&to) } else { !same } {
                    count[2] += 1;
                    seen.insert(m);
                    continue;
                }
                let drop = |notes: bool| {
                    for e in ["own", "key", "full", "log"] { let _ = fs::remove_file(format!("{to}/log/{m}.{e}")); }
                    if !notes { compiled(&to, &m).iter().for_each(|p| _ = fs::remove_file(format!("{to}/{p}"))); }
                };
                drop(false);
                if linked {
                    count[1] += 1;
                    let notes = || ["own", "key"].map(|e| fs::read(format!("{from}/log/{m}.{e}")).ok());
                    let was = notes();
                    for p in compiled(from, &m).into_iter().chain([format!("log/{m}.key"), format!("log/{m}.own")]).filter(|p| Path::new(&format!("{from}/{p}")).exists()) {
                        let new = format!("{to}/{p}");
                        fs::create_dir_all(Path::new(&new).parent().ok_or("no folder")?)?;
                        // the pass can replace it at this moment: then it counts as not compiled
                        if (if p.starts_with("log/") { fs::copy(format!("{from}/{p}"), &new).map(|_| ()) } else { fs::hard_link(format!("{from}/{p}"), &new) }).is_err() {
                            drop(true);
                            break;
                        }
                    }
                    // replaced in between: file and note may be of two compiles
                    if was[0].is_none() || notes() != was { drop(true); }
                }
                seen.insert(m);
            }
            // the builder's note that the compiled files know their module names; without it nothing here counts as compiled
            if fs::exists(format!("{}/lib/.named", self.direct.out))? {
                put(&format!("{at}/build/lib/.named"), b"")?;
            }
            let files: String = seen.iter().map(|m| format!("{}\n", self.all[m])).collect();
            put(&format!("{at}/list.txt"), files.as_bytes())?;
        }
        let ready = start.elapsed().as_secs();
        let this = &*self;
        // everything below as well: only beside a pass, whose folder nobody else may write to
        let deep = asked[0].1;
        let said: Vec<Result<_, String>> = std::thread::scope(|s| {
            let running: Vec<_> = places.iter().map(|at| s.spawn(move || this.build_in(&format!("{at}/src"), &format!("{at}/build"), &format!("{at}/list.txt"), if deep { "" } else { "try" }, if deep { 4.min(this.direct.jobs) } else { 1 }).map_err(|e| e.to_string()))).collect();
            running.into_iter().map(|r| r.join().unwrap_or_else(|_| Err("a try broke off".into()))).collect()
        });
        let mut out = vec![];
        for (k, one) in said.into_iter().enumerate() {
            let (mut rows, _) = one?;
            run.builds += 1;
            let logs = |rows: &BTreeMap<String, Compiled>| rows.iter().filter(|r| *r.1 == Compiled::Error).map(|f| fs::read(format!("{}/build/log/{}.log", places[k], module[f.0])).map_or(String::new(), |b| String::from_utf8_lossy(&b).into_owned())).collect::<String>();
            // that a compiled file is missing or does not fit says nothing about the edits: all of it once more, nothing linked
            if logs(&rows).contains("object file '") {
                say(format!("{file}: a compiled file is missing in its folder, no answer: once more with nothing taken from the pass"));
                fs::remove_dir_all(format!("{}/build", places[k]))?;
                if fs::exists(format!("{}/lib/.named", self.direct.out))? {
                    put(&format!("{}/build/lib/.named", places[k]), b"")?;
                }
                rows = self.build_in(&format!("{}/src", places[k]), &format!("{}/build", places[k]), &format!("{}/list.txt", places[k]), "", 4.min(self.direct.jobs))?.0;
            }
            let red: Vec<&String> = rows.iter().filter(|r| matches!(r.1, Compiled::Error | Compiled::Needs)).map(|r| r.0).collect();
            // an error of the kind that `compile` can cure, or none at all (stopped): there, not here
            let log = red.iter().map(|f| fs::read(format!("{}/build/log/{}.log", places[k], module[*f])).map_or(String::new(), |b| String::from_utf8_lossy(&b).into_owned())).collect::<String>();
            self.spent.0 += crate::direct::cpu_of(&format!("{}/build", places[k]));
            if !red.is_empty() { self.said.insert(file.into(), crate::direct::errors_in(&format!("{}/build", places[k]), file)); }
            if !red.is_empty() && (log.contains("nknown namespace") || !log.contains(": error")) {
                self.wait_for_pass();
                out.push(self.compile(run, &asked[k].0, if deep { Scope::Below(file) } else { Scope::One(file) })?.green);
            } else {
                out.push(red.is_empty());
            }
        }
        say(format!("halving, {} tries at once: {} green, {} s ({ready} s to write them: {} files looked at, {} texts, {} compiled files linked, {} as they were)", asked.len(), out.iter().filter(|x| **x).count(), start.elapsed().as_secs(), count[3], count[0], count[1], count[2]));
        Ok(out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// On a real run, only read: PART_STATE=STATE PART_FILES="A.lean B.lean" cargo test --release part_of -- --ignored --nocapture
    #[test]
    #[ignore]
    fn part_of_a_run_is_as_the_whole() -> Res {
        let state = std::env::var("PART_STATE")?;
        let tree = crate::tree::Tree::open(&state)?;
        let work = crate::direct::for_measuring(&tree, &state)?;
        let mut run: Run = auto_general::store::read(&format!("{state}/run.json"))?;
        // all edits, and every second one
        for off in [vec![], (0..run.edits.len()).step_by(2).collect::<Vec<_>>()] {
            let t = std::time::Instant::now();
            let (whole, _) = work.after(&mut run, &off, |f| work.before(f))?;
            println!("{} edits out, whole, the first time with the list of namespaces: {:?}", off.len(), t.elapsed());
            for file in std::env::var("PART_FILES")?.split_whitespace() {
                let t = std::time::Instant::now();
                let (texts, part) = work.part(&mut run, &off, file)?;
                println!("{} files, {} changed: {:?}: {file}", part.len(), texts.len(), t.elapsed());
                assert!(part.iter().all(|f| texts.get(f) == whole.get(f)), "{file}");
            }
        }
        Ok(())
    }

    /// What a try takes over, and removes before another compile: all records too, or old notes would lie beside a new file.
    #[test]
    fn every_record_goes_with_its_file() {
        let out = format!("{}/auto-compiled-{}", std::env::temp_dir().display(), std::process::id());
        let all = ["ilean/A.B.asked", "ilean/A.B.ilean", "ilean/A.B.used", "lib/A/B.ir", "lib/A/B.olean", "lib/A/B.olean.private"];
        for p in all.iter().chain(&["ilean/A.Bc.asked", "lib/A/Bc.olean", "lib/A/B.olean.new"]) {
            put(&format!("{out}/{p}"), b"x").unwrap();
        }
        let mut found = compiled(&out, "A.B");
        found.sort();
        let _ = fs::remove_dir_all(&out);
        assert_eq!(found, all);
    }
}
