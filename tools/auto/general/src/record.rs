//! One row for everything that was taken back, kept although it costs more, or noticed: nothing happens in silence.
//! What was taken back is never tried again, in no later run either.
use crate::{Res, settings::Cause};
use serde::{Deserialize, Serialize};
use std::{collections::BTreeSet, fs, io::Write};

#[derive(Serialize, Deserialize, Clone, Debug)]
pub struct Row {
    /// `taken-back`, `kept`, or `noted` (no edit can be blamed for it).
    pub outcome: String,
    pub cause: Cause,
    pub kind: String,
    pub file: String,
    pub what: String,
    pub round: usize,
    pub numbers: Option<(f64, f64)>,
    pub message: String,
}

pub struct Record(pub String);

impl Record {
    fn lines(&self) -> Vec<Vec<String>> {
        let text = fs::read_to_string(&self.0).unwrap_or_default();
        text.lines().skip(1).map(|l| l.split('\t').map(String::from).collect()).collect()
    }

    /// Adds a row. After a kill the same thing may be found again: it is not written twice.
    pub fn add(&self, r: &Row) -> Res {
        let (before, after) = r.numbers.map_or(Default::default(), |(a, b)| (a.to_string(), b.to_string()));
        let clean = |s: &str| s.split_whitespace().collect::<Vec<_>>().join(" ");
        let message: String = clean(&r.message).chars().take(300).collect();
        let row = [r.outcome.clone(), r.cause.name().into(), r.kind.clone(), r.file.clone(), clean(&r.what), before, after, r.round.to_string(), message];
        if self.lines().iter().any(|l| l.len() == row.len() && l[..7] == row[..7]) {
            return Ok(());
        }
        let new = !fs::exists(&self.0)?;
        let mut f = fs::OpenOptions::new().create(true).append(true).open(&self.0)?;
        let head = if new { "outcome\tcause\tkind\tfile\tnames\tbefore\tafter\tround\tmessage\n" } else { "" };
        f.write_all(format!("{head}{}\n", row.join("\t")).as_bytes())?;
        Ok(())
    }

    /// Moves the taken-back rows of a kind with one of these words in the message (no words: all of them) into the file `to`, so that these
    /// edits are tried again: for causes that were wrong, or are cured. How many.
    pub fn forget(&self, kind: &str, words: &[String], to: &str) -> Res<usize> {
        let text = fs::read_to_string(&self.0)?;
        let (mut stay, mut go) = (String::new(), String::new());
        for (k, line) in text.lines().enumerate() {
            let l: Vec<&str> = line.split('\t').collect();
            let hit = k > 0 && l.len() > 8 && l[0] == "taken-back" && l[2] == kind && (words.is_empty() || words.iter().any(|w| l[8].contains(w.as_str())));
            let out = if hit { &mut go } else { &mut stay };
            *out += &format!("{line}\n");
        }
        fs::OpenOptions::new().create(true).append(true).open(to)?.write_all(go.as_bytes())?;
        fs::write(format!("{}.new", self.0), stay)?;
        fs::rename(format!("{}.new", self.0), &self.0)?;
        Ok(go.lines().count())
    }

    /// (kind, file, names) of everything ever taken back.
    pub fn taken_back(&self) -> BTreeSet<(String, String, String)> {
        self.lines().into_iter().filter(|l| l.len() > 4 && l[0] == "taken-back").map(|l| (l[2].clone(), l[3].clone(), l[4].clone())).collect()
    }
}
