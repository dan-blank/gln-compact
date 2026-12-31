//! Why a change was not made or did not last: one table for all kinds, and the command `auto why`. `unknown` is a class of its own.
use crate::text::{ends, prefixes, quoted, tokens};
use auto_general::Res;
use std::{collections::{BTreeMap, HashMap}, fs};

/// Is it right that the declaration stays?
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Class {
    Right,
    Open,
}

/// Part of the reason in the plan -> is it right. What is not here counts as open.
const RIGHT: [&str; 11] = ["nobody uses it", "the two say the same, and the other one went", "the general one is proved from it", "its callers would grow", "a call would get longer; no citation: it saves nothing", "frozen", "instance: found by type", "an `example` can use it", "it saves nothing", "syntax that is in use", "text would grow"];

/// Part of the compiler's message -> cause.
const ERRORS: [(&str, &str); 29] = [
    ("gave up:", "suspected only: the search for the edit at fault cost more than it could save"),
    ("not found within", "suspected only: the search for the edit at fault was cut off"),
    ("`fun_prop` was unable", "used by fun_prop without being named"),
    ("nvalid argument name", "a call writes `(x := ...)`"),
    ("end of character literal", "the new text does not parse"),
    ("says something else", "an import gives a statement nobody edited another meaning"),
    ("nexpected token", "the new text does not parse"),
    ("issing cases", "the proof begins with its cases (`| a, b => ..`)"),
    ("ields missing", "a field of a structure has the same name"),
    ("nknown namespace", "last declaration of a namespace that is opened"),
    ("mbiguous", "a short name has two meanings"),
    ("already been declared", "the name exists already"),
    ("already declared", "the name exists already"),
    ("nvalid field", "name found by dot notation (`h.foo`)"),
    ("nknown identifier", "used where Lean leaves no record of it"),
    ("nknown constant", "used where Lean leaves no record of it"),
    ("don't know how to synthesize", "implicit argument no longer inferred"),
    ("is stuck", "implicit argument no longer inferred"),
    ("ailed to synthesize", "instance no longer found"),
    ("id not find", "`rw` does not see through equal copies"),
    ("ype mismatch", "types equal only by unfolding"),
    ("no additional binders", "the text of the proof needs the argument"),
    ("timeout", "too slow"),
    ("nexpected token", "the new text does not parse"),
    ("unction expected", "a call with too many arguments"),
    ("motive is not type correct", "`rw` finds another place now"),
    ("simp made no progress", "a tactic does something else now"),
    ("actic", "a tactic does something else now"),
    ("changes without it", "a statement nobody edited changes"),
];

/// Is it right that a declaration held for this cause stays?
pub fn right(cause: &str) -> bool {
    RIGHT.iter().any(|r| cause.starts_with(r))
}

pub const UNKNOWN: &str = "unknown";

/// The cause of what was taken back. `message` as in record.tsv, `names` those of the edit.
pub fn of(message: &str, names: &[&str]) -> &'static str {
    let halved = message.contains("found by halving");
    let named = quoted(message).into_iter().flat_map(tokens).flat_map(prefixes).any(|w| names.iter().any(|n| ends(n, w.trim_start_matches("_root_."))));
    if let Some(e) = ERRORS.iter().find(|e| message.contains(e.0)) {
        return e.1;
    }
    match () {
        _ if halved && message.starts_with("[@[simp]]") => "used by simp without being named",
        _ if !halved && !named && message.contains("unsolved goals") => "suspected by mistake: its name stood in the goal only",
        _ if message.contains("unsolved goals") => "a tactic does something else now",
        _ => UNKNOWN,
    }
}

/// (file, names) -> message, of what a kind took back.
pub fn messages(state: &str, kind: &str) -> HashMap<(String, String), String> {
    let text = fs::read_to_string(format!("{state}/record.tsv")).unwrap_or_default();
    let rows = text.lines().map(|l| l.split('\t').collect::<Vec<_>>()).filter(|l| l.len() > 8 && l[0] == "taken-back" && l[2] == kind);
    rows.map(|l| ((l[3].into(), l[4].into()), l[8].into())).collect()
}

/// For the column `why`: CAUSE | FILE:LINE: first error. `with`: it only went back because another one did.
pub fn reason(message: &str, id: &str) -> String {
    const WITH: &str = "needed by what is put back: ";
    let own = message.replace(WITH, "");
    let names: Vec<&str> = id.split_whitespace().collect();
    // the names of the one at fault are not in this row
    let cause = if message.contains(WITH) { of(&own, &quoted(&own)) } else { of(&own, &names) };
    format!("{cause}{} | {own}", if message.contains(WITH) { ", went back with another one" } else { "" })
}

/// kind | cause | outcome | class | count | share of all that was planned or held | example
pub fn why(states: &[String]) -> Res {
    let (mut rows, mut all) = (BTreeMap::<(String, String, String, Class), (usize, String)>::new(), BTreeMap::<String, usize>::new());
    for state in states {
        for f in fs::read_dir(format!("{state}/record")).map_err(|e| format!("{state}/record: {e}"))? {
            let path = f?.path();
            let Some(kind) = path.file_stem().and_then(|s| s.to_str()).filter(|_| path.extension().is_some_and(|e| e == "tsv") && !path.to_string_lossy().ends_with(".rows.tsv")) else { continue };
            let messages = messages(state, kind);
            for l in fs::read_to_string(&path)?.lines().skip(1) {
                let l: Vec<&str> = l.split('\t').collect();
                let [file, line, _, old, _, outcome, why, ..] = l[..] else { return Err(format!("{}: a row with {} columns", path.display(), l.len()).into()) };
                *all.entry(kind.into()).or_default() += 1;
                let id = if l[4].is_empty() || l[3].contains(" -> ") || l[3].contains(" := ") { old.to_string() } else { format!("{old} -> {}", l[4]) };
                let why = match outcome {
                    "applied" => continue,
                    // a run of before there were causes
                    "taken back" if !why.contains(" | ") => messages.get(&(file.into(), old.into())).or_else(|| messages.get(&(file.into(), id.clone()))).map_or(UNKNOWN.into(), |m| reason(m, &id)),
                    _ => why.to_string(),
                };
                let (cause, error) = why.split_once(" | ").unwrap_or((&why, ""));
                let cause = cause.split_once(" (or another one than ").map_or(cause, |c| c.0); // one row for all classes
                let class = if outcome == "held" && right(cause) { Class::Right } else { Class::Open };
                let e = rows.entry((kind.into(), cause.into(), outcome.into(), class)).or_insert_with(|| (0, format!("{}:{line} {} {error}", file.rsplit('/').next().unwrap_or(file), old.split(' ').next().unwrap_or("").rsplit('.').next().unwrap_or(""))));
                e.0 += 1;
            }
        }
    }
    let mut rows: Vec<_> = rows.into_iter().collect();
    rows.sort_by_key(|((kind, _, _, class), (n, _))| (kind.clone(), std::cmp::Reverse(*class), std::cmp::Reverse(*n)));
    println!("kind | cause | outcome | is it right | count | share | example");
    for ((kind, cause, outcome, class), (n, example)) in rows {
        let right = if class == Class::Right { "rightly left alone" } else { "open" };
        println!("{kind} | {cause} | {outcome} | {right} | {n} | {:.2} % | {}", 100. * n as f64 / all[&kind] as f64, example.chars().take(160).collect::<String>());
    }
    for (kind, n) in all {
        println!("{kind}: {n} changes in all");
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_prime_in_a_goal_is_no_quotation() {
        let goal = "A.lean:3: unsolved goals T T' : Scheme t' : T' ⟶ Spec";
        assert!(quoted(goal).is_empty());
        assert_eq!(quoted("unknown constant 'A.b'' and `c'`, ‘d’"), ["A.b'", "c'", "d"]);
        assert!(reason(goal, "N.T -> M.T").starts_with("suspected by mistake"));
        assert!(reason("needed by what is put back: A.lean:3: Unknown identifier `x`", "N.y").starts_with("used where Lean leaves no record of it, went back with another one | A.lean:3"));
        assert!(reason("found by halving, A.lean: strange", "N.y").starts_with("unknown | "));
    }
}
