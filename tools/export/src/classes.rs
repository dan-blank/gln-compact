//! The classes of `numbers.tsv` as declarations of a source text: who stays, who goes, and what that costs.
use crate::Res;
use crate::compare::{Names, Place, Sees, code_lines};
use crate::equal::Cited;
use crate::source::{Command, SourceFile};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fmt::Write as _;
use std::path::Path;

/// Writes `members.tsv` (a row per declaration, its name in the compiled file last), `classes.tsv` (a row per class, best first), `callers.tsv` (which files use a member, and which it cites), `known.tsv` (equal to a library constant) and `order.tsv` (equal but for the order of assumptions).
/// The one that stays stands before every user of the others in one fixed order of all files (by height over the imports), so all merges together make no circle.
pub fn classes(mut files: Vec<SourceFile>, numbers: &Path, graph: &Path, statuses: &Path, out: &Path) -> Res {
    let frozen: HashSet<String> = files.iter().filter(|f| f.path == "Challenge.lean").flat_map(|f| f.items.iter().flat_map(|i| i.names.clone())).collect();
    files.retain(|f| f.path != "Challenge.lean");
    let (files, graph, sees) = (&files, Cited::open(graph)?, Sees::new(&files)?);
    let mut names = Names { public: HashMap::new(), private: HashMap::new(), twins: HashMap::new() };
    for (f, file) in files.iter().enumerate() {
        for (i, item) in file.items.iter().enumerate() {
            for name in &item.names {
                let place = (f as u32, i as u32);
                if item.private { names.private.insert((&file.module, name), place) } else { names.public.insert(name, place) };
            }
        }
    }
    let of: HashMap<&str, usize> = files.iter().enumerate().map(|(i, f)| (f.module.as_str(), i)).collect();
    let mut by_size: Vec<usize> = (0..files.len()).collect();
    let bits = |f: usize| &sees.bits[f * sees.width..(f + 1) * sees.width];
    // who sees more stands higher: a file sees all that its imports see, and itself
    by_size.sort_by_cached_key(|&f| (bits(f).iter().map(|b| b.count_ones()).sum::<u32>(), f));
    let mut rank = vec![0u32; files.len()];
    by_size.iter().enumerate().for_each(|(r, &f)| rank[f] = r as u32);
    if files.iter().enumerate().any(|(f, file)| file.imports.iter().filter_map(|m| of.get(m.as_str())).any(|&g| rank[g] >= rank[f])) {
        return Err("the order of files is wrong".into());
    }
    let text = std::fs::read_to_string(numbers)?;
    let rows: Vec<Vec<&str>> = text.lines().map(|l| l.split('\t').collect()).collect();
    let first: Vec<u32> = rows.iter().map(|r| r[3].parse()).collect::<Result<_, _>>()?;
    let owner: Vec<Option<(Place, bool)>> = rows.iter().map(|r| names.owner(r[2])).collect();
    let status = std::fs::read_to_string(statuses)?;
    let status: HashMap<(&str, &str), &str> = status.lines().map(|l| l.split('\t').collect::<Vec<_>>()).map(|r| ((r[1], r[5]), r[6])).collect();
    let item = |p: Place| &files[p.0 as usize].items[p.1 as usize];
    let mut groups: BTreeMap<u32, Vec<u32>> = BTreeMap::new();
    let mut library: BTreeMap<u32, u32> = BTreeMap::new();
    for i in 0..rows.len() as u32 {
        match owner[i as usize] {
            Some((_, true)) if matches!(rows[i as usize][1], "theorem" | "def" | "inductive") => groups.entry(first[i as usize]).or_default().push(i),
            None if !rows[i as usize][2].split('.').any(|p| p.starts_with('_') || p.starts_with("match_") || p.starts_with("inst")) => { library.entry(first[i as usize]).or_insert(i); }
            _ => {}
        }
    }
    let asked: HashSet<Place> = groups.values().filter(|v| v.len() > 1).flatten().filter_map(|&i| Some(owner[i as usize]?.0)).collect();
    let (mut users, mut needs_files): (HashMap<Place, BTreeSet<u32>>, HashMap<Place, BTreeSet<u32>>) = Default::default();
    for i in 0..rows.len() as u32 {
        let Some((by, _)) = owner[i as usize] else { continue };
        for &c in graph.statement(i).iter().chain(graph.value(i)) {
            let Some((p, _)) = owner[c as usize].filter(|(p, _)| *p != by) else { continue };
            if asked.contains(&p) { users.entry(p).or_default().insert(by.0); }
            if asked.contains(&by) { needs_files.entry(by).or_default().insert(p.0); }
        }
    }
    let lines = |i: u32| owner[i as usize].map_or(0, |(p, _)| code_lines(&files[p.0 as usize].code[item(p).start..item(p).end]) as u64);
    let folder = |i: u32, n: usize| owner[i as usize].map_or(String::new(), |(p, _)| files[p.0 as usize].path.split('/').take(n).collect::<Vec<_>>().join("/"));
    let height = |i: u32| owner[i as usize].map_or((0, 0), |(p, _)| (rank[p.0 as usize], p.1));
    let none = BTreeSet::new();
    let used = |i: u32| owner[i as usize].and_then(|(p, _)| users.get(&p)).unwrap_or(&none);
    let (mut members, mut table, mut kept) = (String::new(), vec![], vec![]);
    let (mut callers, mut known) = (String::new(), String::new());
    let mut sums: BTreeMap<String, u64> = BTreeMap::new();
    for (&class, all) in &mut groups {
        all.sort_by_key(|&i| (height(i), i));
        all.dedup_by_key(|i| owner[*i as usize].map(|o| o.0));
        let is_frozen = |i: u32| owner[i as usize].is_some_and(|(p, _)| item(p).names.iter().any(|n| frozen.contains(n)));
        // j can go to i: i stands above j, or at least above every file that uses j
        let takes = |i: u32, j: u32| height(i) < height(j) || height(i).0 < height(j).0 || used(j).iter().all(|&u| rank[u as usize] > height(i).0);
        let could: Vec<bool> = all.iter().map(|&i| all.iter().all(|&j| i == j || is_frozen(j) || takes(i, j))).collect();
        let stays = all.iter().copied().find(|&i| is_frozen(i)).unwrap_or_else(|| all.iter().zip(&could).filter(|c| *c.1).map(|c| *c.0).max_by_key(|&i| (used(i).len(), std::cmp::Reverse(height(i)))).unwrap_or(all[0]));
        kept.push((class, stays));
        for &i in all.iter() {
            let (Some((p, _)), name) = (owner[i as usize], rows[i as usize][2]) else { continue };
            if let Some(&l) = library.get(&class) { writeln!(known, "{class}\t{}\t{}\t{}\t{name}\t{}", all.len(), files[p.0 as usize].path, lines(i), rows[l as usize][2])?; }
            if all.len() > 1 { writeln!(callers, "{class}\t{}\t{}\t{}\t{name}\t{}\t{}", files[p.0 as usize].path, u8::from(item(p).private), u8::from(is_frozen(i)), used(i).iter().map(|&u| files[u as usize].path.as_str()).collect::<Vec<_>>().join(" "), needs_files.get(&p).unwrap_or(&none).iter().map(|&u| files[u as usize].path.as_str()).collect::<Vec<_>>().join(" "))?; }
        }
        if all.len() < 2 { continue }
        let going: Vec<u32> = all.iter().copied().filter(|&j| j != stays && !is_frozen(j) && takes(stays, j)).collect();
        let mut edited: BTreeSet<u32> = going.iter().flat_map(|&j| used(j).iter().copied().chain(owner[j as usize].map(|o| o.0.0))).collect();
        if owner[stays as usize].is_some_and(|(p, _)| item(p).private) { edited.extend(owner[stays as usize].map(|o| o.0.0)); }
        let mut closure = vec![0u64; sees.width];
        for &f in edited.iter().chain(owner[stays as usize].as_ref().map(|o| &o.0.0)) { closure.iter_mut().zip(bits(f as usize)).for_each(|(a, b)| *a |= b); }
        let compiled = closure.iter().map(|b| b.count_ones()).sum::<u32>();
        let cites = |i: u32| -> Vec<u32> { graph.statement(i).iter().chain(if rows[i as usize][1] == "def" { graph.value(i) } else { &[] }).copied().collect() };
        let by_first: HashMap<u32, u32> = cites(stays).into_iter().map(|c| (first[c as usize], c)).collect();
        let (mut saved, mut inside, mut needs) = (0, 0, 0);
        for &j in all.iter() {
            let (Some((p, _)), n) = (owner[j as usize], lines(j)) else { continue };
            let role = if j == stays { "stays" } else if is_frozen(j) { "frozen" } else if takes(stays, j) { "goes" } else { "in the way" };
            let through: Vec<String> = if j == stays { vec![] } else { cites(j).iter().filter_map(|c| by_first.get(&first[*c as usize]).filter(|k| *k != c).map(|k| format!("{} -> {}", rows[*c as usize][2], rows[*k as usize][2]))).collect() };
            let kind = match item(p).command { Command::Theorem => "theorem", Command::Instance => "instance", Command::Other(k) => k, _ => "" };
            let near = all.iter().any(|&k| k != j && folder(k, 2) == folder(j, 2));
            if role == "goes" {
                saved += n;
                if near { inside += n }
                if !through.is_empty() { needs += n }
            }
            let mut put = |k: String, n: u64| *sums.entry(k).or_default() += n;
            put(format!("{role}, {kind}, lines"), n);
            put(format!("{role}, {kind}, n"), 1);
            if role == "goes" { put(format!("goes, {}, {}", if near { "partner in the 2-level folder" } else { "only across" }, if through.is_empty() { "as written" } else { "needs merges below" }), n) }
            if role == "goes" && library.contains_key(&class) { put("goes, a library constant is the same".into(), n) }
            let file = &files[p.0 as usize];
            writeln!(members, "{class}\t{role}\t{}\t{kind}\t{}\t{}\t{}\t{n}\t{}\t{}\t{}\t{}", u8::from(could[all.iter().position(|&k| k == j).unwrap_or(0)]), file.path, item(p).first_line, item(p).last_line, item(p).names.join(" "), status.get(&(file.path.as_str(), item(p).names.join(" ").as_str())).unwrap_or(&"?"), through.join(" | "), rows[j as usize][2])?;
        }
        let folders: BTreeSet<String> = all.iter().map(|&i| folder(i, 2)).collect();
        table.push((saved as f64 / f64::from(compiled), format!("{class}\t{saved}\t{inside}\t{needs}\t{}\t{}\t{compiled}\t{:.3}\t{}\t{}", going.len(), edited.len(), saved as f64 / f64::from(compiled), rows[stays as usize][2], folders.into_iter().collect::<Vec<_>>().join(" "))));
    }
    table.sort_by(|a, b| b.0.total_cmp(&a.0));
    let head = "class\tlines\tof them with a partner in the 2-level folder\tneed merges below\tgo\tedited files\tfiles with all imports\tlines per file\tstays\tfolders\n";
    std::fs::write(out.join("classes.tsv"), head.to_string() + &table.into_iter().map(|t| t.1 + "\n").collect::<String>())?;
    std::fs::write(out.join("members.tsv"), "class\trole\tcould stay\tkind\tfile\tfirst\tlast\tcode lines\tname\tstatus\tbecame equal through\tconstant\n".to_string() + &members)?;
    std::fs::write(out.join("callers.tsv"), "class\tfile\tprivate\tfrozen\tconstant\tfiles that use it\tfiles it cites\n".to_string() + &callers)?;
    std::fs::write(out.join("known.tsv"), "class\tmembers\tfile\tcode lines\tconstant\tlibrary constant\n".to_string() + &known)?;
    let mut orders: BTreeMap<&str, Vec<u32>> = BTreeMap::new();
    kept.iter().filter(|(c, _)| !rows[*c as usize][4].is_empty()).for_each(|&(c, k)| orders.entry(rows[c as usize][4]).or_default().push(k));
    let mut order = vec![];
    for v in orders.values().filter(|v| v.len() > 1) {
        let n = v.iter().map(|&i| lines(i)).sum::<u64>() - v.iter().map(|&i| lines(i)).max().unwrap_or(0);
        let levels = v.iter().map(|&i| rows[i as usize][5]).collect::<BTreeSet<_>>().len() == 1;
        *sums.entry(format!("order table, {}", if levels { "only sides of max" } else { "order of assumptions" })).or_default() += n;
        order.push((n, format!("{n}\t{levels}\t{}\n", v.iter().filter_map(|&i| Some(format!("{}:{}:{}", files[owner[i as usize]?.0.0 as usize].path, item(owner[i as usize]?.0).first_line, rows[i as usize][2]))).collect::<Vec<_>>().join("\t"))));
    }
    order.sort_by(|a, b| b.cmp(a));
    std::fs::write(out.join("order.tsv"), order.into_iter().map(|o| o.1).collect::<String>())?;
    println!("constants with a place in this text {} of {}; frozen names {}", owner.iter().flatten().filter(|o| o.1).count(), rows.len(), frozen.len());
    sums.iter().for_each(|(k, n)| println!("{k}\t{n}"));
    Ok(())
}
