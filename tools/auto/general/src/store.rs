//! Things measured once and kept: a value under a hash of everything it depends on, and tables with one row per build.
use crate::Res;
use serde::{Serialize, de::DeserializeOwned};
use std::{fs, io::Write};

/// One file per name: {"hash": ..., "data": ...}.
pub struct Store(pub String);

impl Store {
    pub fn get<T: DeserializeOwned>(&self, name: &str, hash: &str) -> Option<T> {
        let (h, data): (String, T) = read(&format!("{}/{name}.json", self.0)).ok()?;
        (h == hash).then_some(data)
    }

    pub fn put<T: Serialize>(&self, name: &str, hash: &str, data: &T) -> Res {
        write(&format!("{}/{name}.json", self.0), &(hash, data))
    }
}

pub fn read<T: DeserializeOwned>(path: &str) -> Res<T> {
    Ok(serde_json::from_slice(&fs::read(path)?)?)
}

/// Never leaves half a file behind.
pub fn write<T: Serialize>(path: &str, data: &T) -> Res {
    let new = format!("{path}.new");
    fs::write(&new, serde_json::to_vec(data)?)?;
    Ok(fs::rename(new, path)?)
}

/// Adds a row to a tab-separated table. The first two columns say when and at which commit; a row that repeats the last one
/// in all others is left out (a run that was killed and goes on measures the same again); the answer is
/// whether it was added.
pub fn add_row(path: &str, head: &[&str], row: &[String]) -> Res<bool> {
    let old = fs::read_to_string(path).unwrap_or_default();
    if old.lines().last().is_some_and(|l| l.split('\t').skip(2).eq(row[2..].iter().map(String::as_str))) {
        return Ok(false);
    }
    let head = if old.is_empty() { head.join("\t") + "\n" } else { String::new() };
    let mut f = fs::OpenOptions::new().create(true).append(true).open(path)?;
    f.write_all(format!("{head}{}\n", row.join("\t")).as_bytes())?;
    Ok(true)
}
