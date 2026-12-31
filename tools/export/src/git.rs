//! The Lean files of a revision, without checking anything out. After `tool/debt/src/git.rs`, cut down to revisions.
use crate::Res;
use std::io::{BufRead, BufReader, Read, Write};
use std::process::{Command, Stdio};

pub struct Repo {
    pub dir: String,
}

/// A path and the object with its text.
pub type File = (String, String);

/// The folders with a copy of these tools (gln publishes one in `tools/`), each with a `/` at its end. Their files are no text of the project: never counted, never a user of it.
pub fn tools<'a>(paths: impl Iterator<Item = &'a str>) -> Vec<&'a str> {
    let (mut auto, mut export) = (vec![], std::collections::HashSet::new());
    for p in paths {
        if let Some(d) = p.strip_suffix("auto/build.sh") { auto.push(d) } else if let Some(d) = p.strip_suffix("export/build.sh") { export.insert(d); }
    }
    auto.retain(|d| (d.is_empty() || d.ends_with('/')) && export.contains(d));
    auto
}

impl Repo {
    fn command(&self, args: &[&str]) -> Command {
        let mut c = Command::new("git");
        // Never fetches a missing object, never writes the index.
        c.args(["-C", &self.dir]).args(args).env("GIT_NO_LAZY_FETCH", "1").env("GIT_OPTIONAL_LOCKS", "0");
        c
    }

    pub fn git(&self, args: &[&str]) -> Res<String> {
        let out = self.command(args).output()?;
        if !out.status.success() {
            return Err(format!("git {}: {}", args.join(" "), String::from_utf8_lossy(&out.stderr).trim()).into());
        }
        Ok(String::from_utf8(out.stdout)?)
    }

    pub fn files(&self, revision: &str) -> Res<Vec<File>> {
        let listing = self.git(&["ls-tree", "-r", "-z", revision])?;
        let own = tools(listing.split('\0').filter_map(|e| Some(e.split_once('\t')?.1)));
        let mut files = vec![];
        for entry in listing.split('\0').filter(|e| e.ends_with(".lean")) {
            let (data, path) = entry.split_once('\t').ok_or("ls-tree: an entry without a path")?;
            if own.iter().any(|d| path.starts_with(d)) { continue }
            files.push((path.to_string(), data.rsplit(' ').next().ok_or("ls-tree: an entry without an object")?.to_string()));
        }
        Ok(files)
    }

    /// Calls `work` with path and text of every file, in `threads` threads with a `git cat-file --batch` each; the order stays.
    pub fn read<T: Send>(&self, files: &[File], threads: usize, work: impl Fn(&str, String) -> T + Sync) -> Res<Vec<T>> {
        let size = files.len().div_ceil(threads).max(1);
        std::thread::scope(|scope| {
            let running: Vec<_> = files.chunks(size).map(|part| scope.spawn(|| self.read_part(part, &work).map_err(|e| e.to_string()))).collect();
            let mut out = vec![];
            for thread in running {
                out.extend(thread.join().map_err(|_| "a reading thread panicked")??);
            }
            Ok(out)
        })
    }

    fn read_part<T>(&self, part: &[File], work: &impl Fn(&str, String) -> T) -> Res<Vec<T>> {
        let mut child = self.command(&["cat-file", "--batch"]).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn()?;
        let (mut ask, mut answer) = (child.stdin.take().ok_or("no stdin")?, BufReader::new(child.stdout.take().ok_or("no stdout")?));
        let mut out = vec![];
        for (path, id) in part {
            writeln!(ask, "{id}")?;
            let mut head = String::new();
            answer.read_line(&mut head)?;
            let size = head.trim().rsplit(' ').next().and_then(|n| n.parse::<usize>().ok()).ok_or(format!("git cat-file: {}", head.trim()))?;
            let mut bytes = vec![0; size + 1];
            answer.read_exact(&mut bytes)?;
            bytes.pop();
            out.push(work(path, String::from_utf8(bytes).map_err(|e| format!("{path}: {e}"))?));
        }
        drop(ask);
        child.wait()?;
        Ok(out)
    }
}
