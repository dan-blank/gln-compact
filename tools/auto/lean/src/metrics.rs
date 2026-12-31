//! The measures of a tree after a full build: STATE/table/FOLDER.tsv, one row per build, `all.tsv` for the whole. The columns
//! stand side by side and are never added into one number.
use crate::{blocks::Blocks, text::blank, tree::Tree};
use auto_general::{Res, store::add_row};
use std::{
    collections::{BTreeMap, HashMap},
    process::Command,
};

const COLUMNS: [&str; 19] = [
    "files", "lines", "code", "comments", "blank", "theorems", "definitions", "instances", "types", "unused", "statement_terms",
    "proof_terms", "heartbeats_k", "heartbeats_known", "cpu_s", "peak_gb", "compiled_mb", "longest_chain", "warnings",
];
/// These two are the largest value of the folder, the others the sum.
const LARGEST: [&str; 2] = ["peak_gb", "longest_chain"];

/// Adds the rows; returns the numbers of the whole.
pub fn measure(tree: &Tree, blocks: &Blocks, name: &str) -> Res<Vec<String>> {
    let (facts, imports, modules) = (tree.facts()?, tree.imports()?, tree.modules());
    let mut depth = HashMap::<&str, usize>::new(); // the longest chain of imports that ends here
    for m in modules.keys() {
        let mut todo = vec![m.as_str()];
        while let Some(&x) = todo.last() {
            let missing: Vec<_> = imports[x].iter().map(String::as_str).filter(|i| !depth.contains_key(i)).collect();
            if missing.is_empty() {
                depth.insert(x, 1 + imports[x].iter().map(|i| depth[i.as_str()]).max().unwrap_or(0));
                todo.pop();
            }
            todo.extend(missing);
        }
    }
    let mut of = HashMap::<&str, Vec<usize>>::new();
    (0..blocks.all.len()).for_each(|i| of.entry(&blocks.all[i].module).or_default().push(i));
    let (mut rows, mut dear, mut kinds) = (BTreeMap::<String, [f64; 19]>::new(), vec![], BTreeMap::<String, usize>::new());
    for (m, path) in &modules {
        let (text, cost, mine) = (tree.read(path)?, tree.cost(m), of.get(m.as_str()).map_or(&[][..], |v| v));
        let count = |k: &[&str]| mine.iter().filter(|&&i| k.contains(&blocks.all[i].kind.as_str())).count() as f64;
        let full = |t: &str| t.lines().filter(|l| !l.trim().is_empty()).count() as f64;
        let (lines, filled, code) = (text.lines().count() as f64, full(&text), full(&blank(&text)));
        let warnings: Vec<_> = tree.trace(m).1.into_iter().filter(|w| w.0 == "warning").collect();
        for (_, w) in &warnings {
            let known = w.split_once("set_option linter.").and_then(|x| x.1.split_once(" false")).map(|x| format!("linter.{}", x.0));
            let other = ["deprecated", "sorry", "Try this"].iter().find(|k| w.contains(**k)).map_or("other", |k| k);
            *kinds.entry(known.unwrap_or(other.into())).or_default() += 1;
        }
        let row = [
            1., lines, code, filled - code, lines - filled, count(&["theorem", "lemma"]), count(&["def", "abbrev"]), count(&["instance"]),
            count(&["structure", "class", "inductive"]), mine.iter().filter(|&&i| blocks.dead[i]).count() as f64,
            facts[m].iter().map(|x| x.s).sum::<u64>() as f64, facts[m].iter().map(|x| x.p).sum::<u64>() as f64,
            cost.hb.iter().flat_map(|h| h.values()).sum::<u64>() as f64 / 1000., cost.hb.is_some() as u8 as f64, cost.cpu, cost.gb,
            tree.compiled(m) as f64 / 1e6, depth[m.as_str()] as f64, warnings.len() as f64,
        ];
        dear.extend(cost.hb.into_iter().flatten().map(|(k, v)| (v, k, m)));
        // The tables a file counts in: the whole, its library, its folder.
        let parts: Vec<_> = m.split('.').collect();
        let folder = (parts.len() > 2).then(|| parts[..2].join("."));
        for f in ["all".to_string(), parts[0].to_string()].into_iter().chain(folder) {
            let sum = rows.entry(f).or_insert([0.; 19]);
            for (k, c) in COLUMNS.iter().enumerate() {
                sum[k] = if LARGEST.contains(c) { sum[k].max(row[k]) } else { sum[k] + row[k] };
            }
        }
    }
    let commit = tree.git(&["rev-parse", "--short", "HEAD"])?.trim().to_string() + if tree.git(&["status", "--porcelain", "-uno"])?.is_empty() { "" } else { "+" };
    let time = String::from_utf8(Command::new("date").arg("+%Y-%m-%d %H:%M").output()?.stdout)?.trim().to_string();
    let table = |file: &str, head: &[&str], rest: Vec<String>| {
        let head: Vec<_> = ["time", "commit", "build"].iter().chain(head).copied().collect();
        add_row(&format!("{}/table/{file}.tsv", tree.state), &head, &[vec![time.clone(), commit.clone(), name.into()], rest].concat())
    };
    let shown = |r: &[f64; 19]| -> Vec<String> {
        let digits = |c: &str| if ["heartbeats_k", "cpu_s", "peak_gb", "compiled_mb"].contains(&c) { 1 } else { 0 };
        COLUMNS.iter().zip(r).map(|(c, x)| format!("{x:.*}", digits(c))).collect()
    };
    let mut new = false;
    for (f, r) in &rows {
        new |= table(f, &COLUMNS, shown(r))? && f == "all";
    }
    if !new {
        (dear, kinds) = Default::default(); // measured before
    }
    dear.sort_by(|a, b| b.cmp(a));
    for (v, k, m) in dear.into_iter().take(10) {
        table("dearest", &["heartbeats_k", "declaration", "module"], vec![format!("{:.1}", v as f64 / 1000.), k, m.clone()])?;
    }
    for (k, v) in kinds {
        table("warnings", &["number", "kind"], vec![v.to_string(), k])?;
    }
    Ok(rows.get("all").map(shown).unwrap_or_default())
}

/// What differs between two rows, as text.
pub fn change(before: &[String], after: &[String]) -> String {
    let diff: Vec<_> = COLUMNS.iter().zip(before.iter().zip(after)).filter(|(_, (a, b))| a != b).map(|(c, (a, b))| format!("{c} {a} -> {b}")).collect();
    if diff.is_empty() { "none".into() } else { diff.join("; ") }
}
