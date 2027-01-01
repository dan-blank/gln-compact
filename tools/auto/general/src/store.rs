//! All that is written goes through here. Things that must outlive a power cut: `text`, `write`, `all`, `moved`. Things made anew before anybody
//! reads them, and caches that show themselves whether they are whole: `rough`.
//!
//! The order is always: note (STATE/written.tsv: the sum of what is to stand there), contents beside the old ones, rename; each on disk before the
//! next begins, and all of it before the caller goes on. So a cut leaves what stopping the program leaves, never more (tested: `traps-cut.py`; proved on a model of
//! the disk: `cut_right` in `builder/proof/Cut.lean`, which also says what it takes from the disk).
//! If the disk does not keep its word, the notes show it at the next start (`begin`).
use crate::{Res, watch::hash};
use serde::{Serialize, de::DeserializeOwned};
use std::{collections::{BTreeMap, BTreeSet, HashSet}, fs, io::Write, os::{fd::AsRawFd, unix::fs::MetadataExt}, path::Path, sync::Mutex};

/// One file per name: {"hash": ..., "data": ...}. A cache: half a file is no JSON, so it is measured again.
pub struct Store(pub String);

impl Store {
    pub fn get<T: DeserializeOwned>(&self, name: &str, hash: &str) -> Option<T> {
        let (h, data): (String, T) = read(&format!("{}/{name}.json", self.0)).ok()?;
        (h == hash).then_some(data)
    }

    pub fn put<T: Serialize>(&self, name: &str, hash: &str, data: &T) -> Res {
        rough(&format!("{}/{name}.json", self.0), serde_json::to_vec(&(hash, data))?)
    }
}

pub fn read<T: DeserializeOwned>(path: &str) -> Res<T> {
    let text = fs::read(path).map_err(|e| format!("{path}: {e}"))?;
    serde_json::from_slice(&text).map_err(|e| format!("{path} is damaged: {e}").into())
}

pub fn write<T: Serialize>(path: &str, data: &T) -> Res {
    text(path, serde_json::to_vec(data)?)
}

pub fn text(path: impl AsRef<str>, new: impl Into<Vec<u8>>) -> Res {
    all([Ok((path.as_ref().to_string(), Some(new.into())))])
}

/// Not forced to the disk: after a power cut it can be old, empty or half. Whoever looks at it meanwhile sees a whole one.
pub fn rough(path: impl AsRef<str>, new: impl AsRef<[u8]>) -> Res {
    let path = path.as_ref();
    let beside = format!("{path}.new");
    fs::write(&beside, new).and_then(|_| fs::rename(&beside, path)).map_err(|e| format!("{path}: {e}").into())
}

/// Files together (`None`: it goes), so many at a time that the disk is asked rarely and little is held in memory.
pub fn all(files: impl IntoIterator<Item = Res<(String, Option<Vec<u8>>)>>) -> Res {
    let (mut some, mut size) = (vec![], 0);
    for f in files {
        let f = f?;
        size += f.1.as_ref().map_or(0, Vec::len);
        some.push(f);
        if some.len() == 4096 || size > 64 << 20 {
            batch(&some)?;
            (some, size) = (vec![], 0);
        }
    }
    batch(&some)
}

pub fn moved(from: &str, to: &str) -> Res {
    let old = fs::read(from).map_err(|e| format!("{from}: {e}"))?;
    text(to, old)?; // from here on both are there: the caller has done all before it, so doing the end again changes nothing
    all([Ok((from.to_string(), None))])
}

/// What other programs wrote below these folders is on disk as well.
pub fn settle<'a>(folders: impl IntoIterator<Item = &'a str>) -> Res {
    unsafe extern "C" {
        fn syncfs(fd: i32) -> i32;
    }
    let mut seen = HashSet::new();
    for f in folders {
        let d = fs::File::open(f).map_err(|e| format!("{f}: {e}"))?;
        // SAFETY: a call with one number, that of an open file; it reports what could not be written (Linux 5.8 and later)
        if seen.insert(d.metadata()?.dev()) && unsafe { syncfs(d.as_raw_fd()) } != 0 {
            return Err(format!("{f}: not on disk: {}", std::io::Error::last_os_error()).into());
        }
    }
    Ok(())
}

/// Up to so many files are forced one by one; for more it is cheaper to have the whole disk written.
const FEW: usize = 8;

fn batch(files: &[(String, Option<Vec<u8>>)]) -> Res {
    if files.is_empty() {
        return Ok(());
    }
    let mut notes = NOTES.lock().map_err(|_| "a thread broke off while it wrote")?;
    // a link stays one; and where a folder is new, its own name has to reach the disk as well
    let place = |p: &String| if fs::symlink_metadata(p).is_ok_and(|m| m.is_symlink()) { fs::canonicalize(p).map_or(p.clone(), |x| x.to_string_lossy().into_owned()) } else { p.clone() };
    let files: Vec<(String, &Option<Vec<u8>>)> = files.iter().map(|(p, t)| (place(p), t)).collect();
    let folders: BTreeSet<&str> = files.iter().map(|f| f.0.rsplit_once('/').map_or(".", |x| x.0)).collect();
    let mut many = files.len() > FEW;
    for d in folders.iter().filter(|d| !Path::new(d).is_dir()) {
        fs::create_dir_all(d).map_err(|e| format!("{d}: {e}"))?;
        many = true;
    }
    if let Some(n) = notes.as_mut() {
        n.promise(&files)?;
    }
    let force = |x: &str| fs::File::open(x).and_then(|f| f.sync_all()).map_err(|e| format!("{x}: not on disk: {e}"));
    let one = |path: &str, text: &[u8]| -> std::io::Result<()> {
        let mut f = fs::File::create(format!("{path}.new"))?;
        f.write_all(text)?;
        if let Ok(old) = fs::metadata(path) { f.set_permissions(old.permissions())? }
        if many { Ok(()) } else { f.sync_all() }
    };
    let put = || -> Res {
        for (path, text) in &files {
            if let Some(t) = text { one(path, t).map_err(|e| format!("{path}: not written: {e}"))? }
        }
        if many { settle(folders.iter().copied()) } else { Ok(()) }
    };
    put().inspect_err(|_| files.iter().for_each(|f| _ = fs::remove_file(format!("{}.new", f.0))))?; // the old ones are as they were
    for (path, text) in &files {
        let done = if text.is_some() { fs::rename(format!("{path}.new"), path) } else { fs::remove_file(path) };
        done.or_else(|e| if text.is_none() && e.kind() == std::io::ErrorKind::NotFound { Ok(()) } else { Err(format!("{path}: {e}")) })?;
    }
    if many { settle(folders.iter().copied()) } else { folders.iter().try_for_each(|d| Ok(force(d)?)) }
}

/// Adds a row to a tab-separated table. The first two columns say when and at which commit; a row that repeats the last one
/// in all others is left out (a run that was killed and goes on measures the same again); the answer is
/// whether it was added.
pub fn add_row(path: &str, head: &[&str], row: &[String]) -> Res<bool> {
    let old = lines(path)?;
    if old.lines().last().is_some_and(|l| l.split('\t').skip(2).eq(row[2..].iter().map(String::as_str))) {
        return Ok(false);
    }
    add(path, old, &head.join("\t"), &row.join("\t"))?;
    Ok(true)
}

/// A table as it is; empty if there is none. That it cannot be read is an error: it would be written anew, without what it held.
pub fn lines(path: &str) -> Res<String> {
    if fs::exists(path)? { fs::read_to_string(path).map_err(|e| format!("{path}: {e}").into()) } else { Ok(String::new()) }
}

/// `old` with one row more; whole again each time, so no row can be half.
pub fn add(path: &str, mut old: String, head: &str, row: &str) -> Res {
    if old.is_empty() {
        old = head.to_string();
    }
    if !old.ends_with('\n') {
        old.push('\n');
    }
    text(path, old + row + "\n")
}

/// The notes of the state folder this program works in: `batch TAB place TAB bytes TAB sum`, the first row `boot TAB id`.
struct Notes {
    roots: [(String, &'static str); 2],
    batch: u64,
    known: HashSet<String>,
}

static NOTES: Mutex<Option<Notes>> = Mutex::new(None);
const GONE: &str = "-\t-";

fn sum(text: Option<&[u8]>) -> String {
    text.map_or(GONE.into(), |t| format!("{}\t{:016x}", t.len(), hash(&t)))
}

impl Notes {
    fn name(&self, path: &str) -> Option<String> {
        self.roots.iter().find_map(|(r, n)| Some(format!("{n}{}", path.strip_prefix(r.as_str())?.strip_prefix('/')?)))
    }

    /// On disk before the files are touched. Of a file that is new to the notes also what stands there now: that is right until it is replaced.
    fn promise(&mut self, files: &[(String, &Option<Vec<u8>>)]) -> Res {
        self.batch += 1;
        let mut rows = String::new();
        for (path, text) in files {
            let Some(name) = self.name(path) else { continue };
            if !self.known.contains(&name) {
                rows += &format!("{}\t{name}\t{}\n", self.batch, sum(fs::read(path).ok().as_deref()));
                self.known.insert(name.clone());
            }
            rows += &format!("{}\t{name}\t{}\n", self.batch, sum(text.as_deref()));
        }
        let path = format!("{}/written.tsv", self.roots[0].0);
        let done = fs::OpenOptions::new().append(true).open(&path).and_then(|mut f| { f.write_all(rows.as_bytes())?; f.sync_data() });
        done.map_err(|e| format!("{path}: {e}").into())
    }
}

/// What the notes say and what is there.
pub struct Look {
    /// Name -> what is wrong with it.
    pub harm: BTreeMap<String, String>,
    pub files: usize,
    /// The computer was started again since.
    pub restarted: bool,
    /// By the notes, a run was at work: its `run.json` has to be there.
    pub open: bool,
    /// The notes to go on with: name -> bytes and sum.
    rows: BTreeMap<String, String>,
}

fn boot() -> String {
    std::env::var("BOOT_ID").ok().or_else(|| fs::read_to_string("/proc/sys/kernel/random/boot_id").ok()).unwrap_or_default().trim().to_string()
}

/// None: there are no notes. `whole`: look at everything; else, when no run is open, only at what lies in the state folder (the tree may have been
/// changed by others since).
pub fn look(state: &str, tree: &str, whole: bool) -> Res<Option<Look>> {
    let path = format!("{state}/written.tsv");
    if !fs::exists(&path)? {
        return Ok(None);
    }
    let (text, mut harm) = (String::from_utf8_lossy(&fs::read(&path)?).into_owned(), BTreeMap::new());
    // name -> batch and sum of the last row and of the one before it
    let (mut said, mut last) = (BTreeMap::<&str, (u64, &str, &str)>::new(), 0);
    let row = |l: &'_ str| -> Option<(u64, usize, usize)> {
        let mut at = l.match_indices('\t').map(|x| x.0);
        let (a, b, c) = (at.next()?, at.next()?, at.next()?);
        (l.ends_with('\n') && (l[b + 1..].trim_end() == GONE || l[c + 1..].trim_end().len() == 16)).then_some((l[..a].parse().ok()?, a, b))
    };
    let (mut rows, mut torn) = (text.split_inclusive('\n'), None);
    let first = rows.next().filter(|l| l.ends_with('\n')).and_then(|l| l.strip_prefix("boot\t"));
    if first.is_none() { harm.insert("state/written.tsv".into(), "empty, or its first row is damaged".into()); }
    let was = first.unwrap_or_default().trim();
    for (k, l) in rows.enumerate() {
        // rows that broke off at the very end: their files were not touched yet
        let Some((n, a, b)) = row(l) else { torn.get_or_insert(k + 2); continue };
        if let Some(t) = torn.filter(|_| n > last) { _ = harm.insert("state/written.tsv".into(), format!("row {t} is damaged")) }
        last = n;
        let now = l[b + 1..].trim_end();
        let e = said.entry(&l[a + 1..b]).or_insert((n, now, now)); // no row before it: then only this one is right (`gone_silent` in Cut.lean)
        *e = (n, now, e.1);
    }
    let open = said.get("state/run.json").is_some_and(|x| x.1 != GONE) || first.is_none() && fs::exists(format!("{state}/run.json"))?;
    let asked: Vec<_> = said.into_iter().filter(|(n, _)| whole || open || n.starts_with("state/") && !n.starts_with("state/before/")).collect();
    let seen = |n: &str| sum(fs::read(n.strip_prefix("state/").map_or_else(|| format!("{tree}/{}", &n[5..]), |x| format!("{state}/{x}"))).ok().as_deref());
    let parts: Vec<Vec<String>> = std::thread::scope(|s| {
        let all: Vec<_> = asked.chunks(asked.len() / 8 + 1).map(|c| s.spawn(|| c.iter().map(|x| seen(x.0)).collect())).collect();
        all.into_iter().map(|t| t.join().map_err(|_| "a thread broke off")).collect::<Result<_, _>>()
    })?;
    let mut keep = BTreeMap::new();
    for ((name, (n, now, before)), is) in asked.iter().zip(parts.iter().flatten()) {
        // only of the last batch it is open whether it was done
        let good = is == now || *n == last && is == before;
        if !good {
            let bytes = |s: &str| if s == GONE { "nothing".into() } else { format!("{} bytes", s.split('\t').next().unwrap_or("")) };
            harm.insert(name.to_string(), format!("{} there, {} written{}", bytes(is), bytes(now), if bytes(is) == bytes(now) { ", other contents" } else { "" }));
        }
        keep.insert(name.to_string(), if good { is.clone() } else { now.to_string() });
    }
    Ok(Some(Look { harm, files: asked.len(), restarted: was != boot(), open, rows: keep }))
}

/// From here on everything that is written below these two folders is noted. Says what is not as it was written; if that is something the run is
/// made from (`root`), nothing is begun. The answer is whether the computer was started again since the last time.
pub fn begin(state: &str, tree: &str, root: impl Fn(&str) -> bool) -> Res<bool> {
    let (path, was) = (format!("{state}/written.tsv"), look(state, tree, false)?);
    if was.is_none() && fs::exists(format!("{state}/run.json"))? {
        crate::say("the run that goes on here has no written.tsv: whether its files are whole cannot be seen");
    }
    let (mut rows, mut restarted) = (BTreeMap::new(), false);
    if let Some(l) = was {
        restarted = l.restarted;
        if restarted && l.open {
            crate::say(format!("the computer was started again since: {} files looked at, {} are not as they were written", l.files, l.harm.len()));
        }
        let bad: Vec<String> = l.harm.iter().filter(|h| root(h.0) && l.open).map(|(n, w)| format!("{n}: {w}")).collect();
        for (n, w) in l.harm.iter().take(20) {
            crate::say(format!("NOT AS WRITTEN: {n}: {w}"));
        }
        if !bad.is_empty() {
            return Err(format!("{} files that this run is made from are not as they were written (a power cut, or somebody changed them); nothing was changed:\n{}\nBegin again with the tree from git and a new state folder. If the change was meant: remove {path}", bad.len(), bad.iter().take(20).cloned().collect::<Vec<_>>().join("\n")).into());
        }
        rows = l.rows;
    }
    let text = format!("boot\t{}\n{}", boot(), rows.iter().map(|(n, s)| format!("0\t{n}\t{s}\n")).collect::<String>());
    *NOTES.lock().map_err(|_| "no notes")? = None;
    self::text(&path, text)?;
    *NOTES.lock().map_err(|_| "no notes")? = Some(Notes { roots: [(state.into(), "state/"), (tree.trim_end_matches('/').into(), "tree/")], batch: 0, known: rows.into_keys().collect() });
    Ok(restarted)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// What a disk that forgets forced writes can leave right after a start: a file gone, the notes empty. Without the cure both pass.
    #[test]
    fn damage_right_after_a_start_is_named() {
        let s = std::env::temp_dir().join(format!("store-{}", std::process::id())).to_string_lossy().into_owned();
        let _ = fs::remove_dir_all(&s);
        fs::create_dir_all(format!("{s}/before")).unwrap();
        for f in ["run.json", "before/A"] { fs::write(format!("{s}/{f}"), "whole").unwrap() }
        let row = |f: &str| format!("0\tstate/{f}\t{}\n", sum(Some(b"whole")));
        fs::write(format!("{s}/written.tsv"), format!("boot\tx\n{}{}", row("before/A"), row("run.json"))).unwrap();
        let named = || { let l = look(&s, &s, false).unwrap().unwrap(); (l.open, l.harm.into_keys().collect::<Vec<_>>().join(" ")) };
        assert_eq!(named(), (true, String::new()));
        fs::remove_file(format!("{s}/before/A")).unwrap();
        assert_eq!(named(), (true, "state/before/A".into()));
        fs::write(format!("{s}/written.tsv"), "").unwrap();
        assert_eq!(named(), (true, "state/written.tsv".into()));
        fs::remove_dir_all(&s).unwrap();
    }
}
