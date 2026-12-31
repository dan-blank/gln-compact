//! checks pick NEW WANTED OUT HOURS: which of the WANTED files (paths, one a line) to compile as a test in HOURS of processor time, cheapest first, with all that they import.
//! Settings: BUILD (the builder, default `python3 -I ../builder/build.py`; it is asked with DRY=1 what is in the store), STORE, TIMES (table of measured times: file, ..),
//! COST_COL (4: the column of the processor seconds, from 1), ILEAN and LINT (1). A file without a measured time counts with the median of the others, never as nothing.
//! Written: OUT/closed.txt, OUT/dry/, OUT/test.txt. Printed: the count, the cost and the command that starts the test. Nothing is compiled here.
use crate::{Res, env, home, imports, lines, or, read, write};
use std::{collections::{HashMap, HashSet}, fs, path::Path, process::Command};

pub fn pick(a: &[String]) -> Res<i32> {
    let [new, wanted, out, hours] = a else { return Err("checks pick NEW WANTED OUT HOURS".into()) };
    let (store, times, budget) = (env("STORE")?, env("TIMES")?, hours.parse::<f64>().map_err(|_| "HOURS is no number")? * 3600.0);
    if !Path::new(&store).is_dir() { return Err(format!("STORE: no folder {store}")) }
    fs::create_dir_all(out).map_err(|e| format!("{out}: {e}"))?;
    let out = fs::canonicalize(out).map_err(|e| e.to_string())?.display().to_string();
    // the wanted files and all that they import
    let want: Vec<String> = read(wanted)?.lines().filter(|l| !l.is_empty()).map(|l| l.split('\t').next().unwrap().into()).collect();
    if want.is_empty() { return Err(format!("no file in {wanted}")) }
    let (mut no, mut files, mut above, mut todo) = (HashMap::<String, usize>::new(), Vec::<String>::new(), Vec::<Vec<usize>>::new(), want.clone());
    let mut asks: Vec<Vec<String>> = vec![];
    while let Some(f) = todo.pop() {
        if no.contains_key(&f) { continue }
        let i: Vec<String> = imports(&read(Path::new(new).join(&f))?).iter().map(|l| l.split(' ').next_back().unwrap().replace('.', "/") + ".lean").filter(|g| Path::new(new).join(g).is_file()).collect();
        no.insert(f.clone(), files.len()); files.push(f); todo.extend(i.iter().cloned()); asks.push(i);
    }
    for i in &asks { above.push(i.iter().map(|g| no[g]).collect()) }
    let closed = format!("{out}/closed.txt"); let mut sorted = files.clone(); sorted.sort(); write(&closed, &lines(&sorted))?;
    // what the builder would do with them
    let build = env("BUILD").unwrap_or(format!("python3 -I {}", home()?.join("../builder/build.py").display())); let b: Vec<&str> = build.split_whitespace().collect();
    let (ilean, lint, dry) = (or("ILEAN", "1"), or("LINT", "1"), format!("{out}/dry")); let _ = fs::remove_dir_all(&dry);
    let o = Command::new(b[0]).args(&b[1..]).args([new, &dry, &closed]).envs([("DRY", "1"), ("MISSING_MAX", "1000000000"), ("STORE", &store), ("ILEAN", &ilean), ("LINT", &lint)]).output().map_err(|e| format!("{build}: {e}"))?;
    let said = String::from_utf8_lossy(&o.stderr).into_owned() + &String::from_utf8_lossy(&o.stdout); write(format!("{out}/dry.log"), &said)?;
    if !o.status.success() { return Err(format!("the dry run ended with {}: {}", o.status, said.lines().last().unwrap_or("nothing said"))) }
    let start = read(format!("{dry}/start.tsv"))?; let mut have = vec![false; files.len()]; let mut rows = 0;
    for l in start.lines() { let (f, w) = l.split_once('\t').ok_or("start.tsv: no row")?; if let Some(&i) = no.get(f) { rows += 1; have[i] = matches!(w, "finished" | "from the store") } }
    if rows != files.len() { return Err(format!("the dry run tells of {rows} of {} files", files.len())) }
    // what they cost
    let col: usize = or("COST_COL", "4").parse().ok().filter(|n| *n > 1).ok_or("COST_COL is no column")?; let mut cost = vec![None; files.len()];
    for l in read(&times)?.lines() { let c: Vec<&str> = l.split('\t').collect(); if let Some(&i) = no.get(c[0]) && c.get(1) != Some(&"error") && let Some(s) = c.get(col - 1).and_then(|x| x.parse::<f64>().ok()).filter(|s| *s > 0.0) { cost[i] = Some(s) } }
    let mut m: Vec<f64> = cost.iter().flatten().copied().collect(); m.sort_by(f64::total_cmp);
    if m.is_empty() { return Err(format!("{times} has no time for any of these files in column {col}")) }
    let mid = m[m.len() / 2]; let took = |i: usize| cost[i].unwrap_or(mid);
    // the cheapest next, until the time is used up
    let below = |f: usize, have: &[bool]| { let (mut s, mut seen, mut v) = (vec![f], HashSet::from([f]), vec![]); while let Some(x) = s.pop() { if !have[x] { v.push(x) } for &y in &above[x] { if seen.insert(y) { s.push(y) } } } v };
    let mut left: Vec<(usize, Vec<usize>)> = want.iter().map(|f| no[f]).collect::<HashSet<_>>().into_iter().filter(|f| !have[*f]).map(|f| (f, below(f, &have))).collect(); left.sort();
    let (all, stored) = (left.len(), have.iter().filter(|h| **h).count()); let (mut spent, mut taken, mut guess, mut next) = (0.0, 0, 0, 0.0);
    while !left.is_empty() {
        let (k, c) = left.iter().enumerate().map(|(k, x)| (k, x.1.iter().map(|&i| took(i)).sum::<f64>())).min_by(|a, b| a.1.total_cmp(&b.1)).unwrap();
        if spent + c > budget { next = c; break }
        for i in left.swap_remove(k).1 { have[i] = true; guess += cost[i].is_none() as usize } spent += c; taken += 1;
        left.iter_mut().for_each(|x| x.1.retain(|&i| !have[i]));
    }
    let mut test: Vec<String> = (0..files.len()).filter(|&i| have[i]).map(|i| files[i].clone()).collect(); test.sort(); write(format!("{out}/test.txt"), &lines(&test))?;
    println!("{} wanted, {} with all they import; {stored} are in the store, {} of the wanted among them", want.len(), files.len(), want.len() - all);
    println!("{taken} of the other {all} wanted are taken: {} files to compile, {:.2} processor h, {guess} of them without a measured time, counted with the median {mid:.1} s", test.len() - stored, spent / 3600.0);
    if !left.is_empty() { println!("the next would cost {:.2} h", next / 3600.0) }
    if taken == 0 && all > 0 { return Err("nothing to compile fits into the time".into()) }
    let keep: String = ["LEAN", "PROJECTS", "LAKEFILE", "TOOLS", "LEANV", "EXTRA"].iter().filter_map(|k| Some(format!("{k}={} ", env(k).ok()?))).collect();
    println!("START\t{keep}STORE={store} ILEAN={ilean} LINT={lint} MISSING_MAX={} {build} {new} {out}/build {out}/test.txt", test.len() - stored);
    Ok(0)
}
