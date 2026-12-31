//! Profiles: what an edit may make worse, by how much, and which moves a goal wants. profiles.toml says how one is written.
use crate::Res;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

#[derive(Serialize, Deserialize, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
#[serde(rename_all = "lowercase")]
pub enum Cause {
    /// It does not compile.
    Compile,
    /// Something nobody edited is different now.
    Face,
    /// What the main results rest on is different now.
    Axioms,
    /// The edited thing needs much more work to check.
    Dearer,
    /// The edited file needs much more time.
    Slower,
    /// The profile does not want it: seen in the text, before anything is compiled.
    Profile,
}
pub const CAUSES: [(Cause, &str); 6] =
    [(Cause::Compile, "compile"), (Cause::Face, "face"), (Cause::Axioms, "axioms"), (Cause::Dearer, "dearer"), (Cause::Slower, "slower"), (Cause::Profile, "profile")];

impl Cause {
    pub fn name(self) -> &'static str {
        CAUSES[self as usize].1
    }
}

/// What can be read off the text of an edit, and what only a compile shows.
pub const TEXT: [&str; 5] = ["code", "statements", "long_proofs", "longest_proof", "declarations"];
const COMPILED: [&str; 2] = ["heartbeats", "seconds"];

/// Worse by more than so many percent and by more than this amount; `reason`: then it is taken back, else only a row says so.
#[derive(Clone, Copy, PartialEq, Debug, Default)]
pub struct Limit {
    percent: f64,
    amount: f64,
    free: bool,
}

impl Limit {
    fn parse(value: &str) -> Option<Limit> {
        let v = value.trim_matches('"');
        if v == "any" {
            return Some(Limit { percent: 0., amount: f64::INFINITY, free: true });
        }
        let (free, v) = v.strip_prefix("show ").map_or((false, v), |v| (true, v));
        let mut l = Limit { free, ..Default::default() };
        for part in v.split(" and ") {
            match part.trim().strip_suffix('%') {
                Some(p) => l.percent = p.parse().ok()?,
                None => l.amount = part.trim().parse().ok()?,
            }
        }
        Some(l)
    }

    pub fn passed(&self, before: f64, after: f64) -> bool {
        after > before * (1. + self.percent / 100.) && after - before > self.amount
    }
}

#[derive(Clone, Debug, Default)]
pub struct Settings {
    pub name: String,
    moves: Vec<String>,
    used: Vec<String>,
    limits: BTreeMap<String, Limit>,
}

pub const PROFILES: &str = include_str!("../../profiles.toml");

impl Settings {
    /// The profile `name` of the tool, then what `own` says instead under the same name. An unknown name or value is an error.
    pub fn parse(name: &str, own: &str) -> Res<Self> {
        let (mut s, mut inside, mut there) = (Settings { name: name.into(), ..Default::default() }, false, false);
        for (n, line) in PROFILES.lines().chain(own.lines()).enumerate() {
            let line = line.split('#').next().unwrap_or("").trim();
            let bad = || match n.checked_sub(PROFILES.lines().count()) {
                Some(n) => format!("the run's own profiles.toml, line {}: `{line}` is not understood", n + 1),
                None => format!("profiles.toml, line {}: `{line}` is not understood", n + 1),
            };
            if let Some(section) = line.strip_prefix('[').and_then(|l| l.strip_suffix(']')) {
                inside = section == name;
                there |= inside;
                continue;
            }
            if line.is_empty() || !inside {
                continue;
            }
            let (key, value) = line.split_once('=').map(|(k, v)| (k.trim(), v.trim())).ok_or_else(bad)?;
            let list = |known: &[&str]| -> Res<Vec<String>> {
                let all = value.strip_prefix('[').and_then(|v| v.strip_suffix(']')).ok_or_else(bad)?;
                let all: Vec<_> = all.split(',').map(|w| w.trim().trim_matches('"').to_string()).filter(|w| !w.is_empty()).collect();
                if all.iter().all(|w| known.contains(&w.as_str())) { Ok(all) } else { Err(bad().into()) }
            };
            match key {
                "moves" => s.moves = list(&["delete", "merge", "simp", "assume", "weaken"])?,
                "used" => s.used = list(&["public", "marked"])?,
                _ if TEXT.contains(&key) || COMPILED.contains(&key) => _ = s.limits.insert(key.into(), Limit::parse(value).ok_or_else(bad)?),
                _ => return Err(bad().into()),
            }
        }
        if there { Ok(s) } else { Err(format!("there is no profile `{name}`").into()) }
    }

    /// `name`: from config.json. STATE/profiles.toml need not be there.
    pub fn read(state: &str, name: Option<&str>) -> Res<Self> {
        let own = format!("{state}/profiles.toml");
        if std::fs::exists(format!("{state}/settings.toml"))? {
            return Err(format!("{state}/settings.toml is no longer read: say it in {own}").into());
        }
        Self::parse(name.unwrap_or("gln"), &if std::fs::exists(&own)? { std::fs::read_to_string(own)? } else { String::new() })
    }

    pub fn wants(&self, a_move: &str) -> Res {
        if self.moves.iter().any(|m| m == a_move) { Ok(()) } else { Err(format!("the profile `{}` has no `{a_move}` among its moves", self.name).into()) }
    }

    pub fn used(&self, what: &str) -> bool {
        self.used.iter().any(|u| u == what)
    }

    pub fn limit(&self, column: &str) -> Limit {
        self.limits.get(column).copied().unwrap_or_default()
    }

    /// Only a row, nothing is taken back.
    pub fn keeps(&self, cause: Cause) -> bool {
        match cause {
            Cause::Dearer => self.limit("heartbeats").free,
            Cause::Slower => self.limit("seconds").free,
            _ => false,
        }
    }

    /// Why an edit is not wanted that changes the columns `TEXT` like this. What a compile alone can show to be better
    /// (`gains`) is a reason for it as well.
    pub fn refuses(&self, before: [f64; 5], after: [f64; 5], gains: bool) -> Option<String> {
        let each = || TEXT.iter().zip(before.into_iter().zip(after)).map(|(c, (a, b))| (c, self.limit(c), a, b));
        if let Some((c, _, a, b)) = each().find(|(_, l, a, b)| !l.free && l.passed(*a, *b)) {
            return Some(format!("{c} {a} -> {b}, more than the profile `{}` allows", self.name));
        }
        (!gains && !each().any(|(_, l, a, b)| !l.free && b < a)).then(|| format!("nothing gets better that the profile `{}` counts", self.name))
    }
}
