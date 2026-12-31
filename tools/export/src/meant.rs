//! What Lean itself says a written name means: from the `.ilean` files of a compile, which list for every constant the places in the text that mean it.
//! Only an index of exactly this text counts. A place without an answer stays in doubt.
use crate::Res;
use crate::compare::{Names, Place, THREADS};
use crate::source::SourceFile;
use std::collections::{HashMap, HashSet};

/// No declaration of the repository: a library constant.
const OTHER: Place = (u32::MAX, u32::MAX);

/// For each file with an index: the bytes from and to, and the declaration that Lean found there.
#[derive(Default)]
pub struct Meant {
    of: Vec<Option<Vec<(u32, u32, Place)>>>,
}

/// The bytes where each line of the text starts.
fn starts(text: &str) -> Vec<usize> {
    std::iter::once(0).chain(text.match_indices('\n').map(|m| m.0 + 1)).collect()
}

/// Lean counts UTF-16 units in a line.
fn byte(text: &str, starts: &[usize], line: u64, unit: u64) -> Option<u32> {
    let from = *starts.get(line as usize)?;
    let mut left = unit as usize;
    for (at, c) in text[from..].char_indices() {
        if left == 0 {
            return Some((from + at) as u32);
        }
        left = left.checked_sub(c.len_utf16())?;
    }
    (left == 0).then_some(text.len() as u32)
}

fn read(file: &SourceFile, index: &str, files: &[SourceFile], names: &Names, modules: &HashSet<&str>) -> Res<Vec<(u32, u32, Place)>> {
    let json: serde_json::Value = serde_json::from_str(index)?;
    let starts = starts(&file.text);
    let mut out = vec![];
    for (key, places) in json["references"].as_object().ok_or("an index without `references`")? {
        let key: serde_json::Value = serde_json::from_str(key)?;
        let Some(name) = key["c"]["n"].as_str() else { continue };
        // An old build has a path in place of the module in private names.
        let module = key["c"]["m"].as_str().map(|m| if json["module"].as_str() == Some(m) { file.module.as_str() } else { m });
        let own = name.strip_prefix("_private.").and_then(|r| r.split_once(".0.")).zip(module).map(|(r, m)| format!("_private.{m}.0.{}", r.1));
        let owner = match (names.twins.get(name), names.owner(own.as_deref().unwrap_or(name))) {
            // Several files declare the name: the module says which one is meant.
            (Some(twins), _) => twins.iter().copied().find(|p| Some(files[p.0 as usize].module.as_str()) == module),
            (None, Some(o)) => Some(o.0),
            // It was declared in one of our files and is not any more: the index is older than the change, so no answer.
            (None, None) => (!module.is_some_and(|m| modules.contains(m))).then_some(OTHER),
        };
        let Some(owner) = owner else { continue };
        for range in places["usages"].as_array().into_iter().flatten().chain([&places["definition"]]) {
            let n = |k: usize| range.get(k).and_then(serde_json::Value::as_u64);
            let (Some(a), Some(b), Some(c), Some(d)) = (n(0), n(1), n(2), n(3)) else { continue };
            let (from, to) = (byte(&file.text, &starts, a, b), byte(&file.text, &starts, c, d));
            out.push((from.ok_or("an index of another text")?, to.ok_or("an index of another text")?, owner));
        }
    }
    out.sort_unstable();
    out.dedup();
    Ok(out)
}

impl Meant {
    /// `table`: per line a file of the repository and its index.
    pub fn read(files: &[SourceFile], names: &Names, table: &str) -> Res<Meant> {
        let table = std::fs::read_to_string(table)?;
        let of: HashMap<&str, &str> = table.lines().filter_map(|l| l.split_once('\t')).collect();
        let modules: HashSet<&str> = files.iter().map(|f| f.module.as_str()).collect();
        let next = std::sync::atomic::AtomicUsize::new(0);
        let one = |f: usize| of.get(files[f].path.as_str()).and_then(|p| read(&files[f], &std::fs::read_to_string(p).ok()?, files, names, &modules).ok());
        let mut all: Vec<_> = std::thread::scope(|scope| {
            let work = || std::iter::from_fn(|| Some(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed)).filter(|&f| f < files.len())).map(|f| (f, one(f))).collect::<Vec<_>>();
            let running: Vec<_> = (0..THREADS).map(|_| scope.spawn(work)).collect();
            running.into_iter().flat_map(|t| t.join().expect("a reading thread does not panic")).collect()
        });
        all.sort_unstable_by_key(|x| x.0);
        Ok(Meant { of: all.into_iter().map(|x| x.1).collect() })
    }

    pub fn has(&self, file: u32) -> bool {
        self.of.get(file as usize).is_some_and(Option::is_some)
    }

    /// The places in a part of a file that mean a declaration of the repository.
    pub fn within(&self, file: u32, from: usize, to: usize) -> impl Iterator<Item = &(u32, u32, Place)> {
        let all = self.of.get(file as usize).and_then(Option::as_deref).unwrap_or(&[]);
        let first = all.partition_point(|r| (r.0 as usize) < from);
        all[first..].iter().take_while(move |r| (r.0 as usize) < to).filter(|r| r.2 != OTHER)
    }

    /// Whether the word at these bytes means `to`. None: Lean says nothing about this place.
    pub fn is(&self, file: u32, word: (u32, u32), to: Place) -> Option<bool> {
        let all = self.of.get(file as usize)?.as_ref()?;
        let near = &all[..all.partition_point(|r| r.0 <= word.0)];
        // No name is longer than this.
        let covering = near.iter().rev().take_while(|r| word.0 - r.0 < 400).filter(|r| r.1 >= word.1);
        covering.fold(None, |found, r| Some(found == Some(true) || r.2 == to))
    }
}
