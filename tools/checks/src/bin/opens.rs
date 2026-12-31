// opens TREE [PACKAGES...]: every `open`, `export` whose namespace no file below declares ("unknown namespace"), and names in brackets
// (`open X (a)`, `hiding a`, `renaming a → b`, `export X (a)`) that nothing below declares. Reads text only; its own reader, nothing from tool/auto.
// Those in brackets are told only with NAMES=1: fields and generated names are not read, about 900 false ones on HEAD.
// As Lean 4.34 does it (AddDecl.lean `registerNamePrefixes`, ResolveName.lean `resolveNamespace`, Elab/Open.lean): a namespace is made by a
// `namespace` line, by every declaration for what stands BEFORE its last dot (`def A.J2` makes A, not A.J2), and by a structure, class or
// inductive for its own name (S.mk, S.rec). `def`s with helpers (A.J2.match_1, `where go`) make one too, but no `open` of gln HEAD lives from that: told as wrong.
// PACKAGES: folders with the text of Lean, Mathlib, ...; seen only when imported, like our own files.
// Lines on stdout: FILE:LINE, class, what is asked for. Exit 1 if there is one that is surely wrong, 0 if none, 2 if it could not look.
#![allow(dead_code)]
include!("../names.rs");

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.is_empty() { eprintln!("opens TREE [PACKAGES...]"); std::process::exit(2) }
    let mut files = vec![];
    find(&args[0], "", &mut files);
    let ours = files.len();
    args[1..].iter().for_each(|p| find(p, "", &mut files));
    if ours == 0 { eprintln!("no files in {}", args[0]); std::process::exit(2) }
    let read: Vec<File> = par(&files, |_, (r, f)| read(&load(r, f)));
    let mut at = HashMap::<String, usize>::new();
    files.iter().enumerate().for_each(|(i, f)| { at.entry(f.1[..f.1.len() - 5].replace('/', ".")).or_insert(i); });
    // what is asked for, as written
    let mut want = HashSet::<String>::new();
    for e in read[..ours].iter().flat_map(|f| &f.evs) {
        if let Ev::Open { names, ids, .. } = e {
            for n in names { let n = n.trim_start_matches("_root_."); want.insert(n.into()); ids.iter().for_each(|i| { want.insert(format!("{n}.{i}")); }) }
        }
    }
    // the names that matter: each is asked for, or ends so
    let gives: Vec<Vec<String>> = par(&read, |_, f| {
        let (mut w, mut o) = (Walk::default(), HashSet::new());
        for e in &f.evs { w.step(e, &mut |n, c| if c == 't' || tails(n).any(|t| want.contains(t)) { o.insert(format!("{c}{n}")); }) }
        o.into_iter().collect()
    });
    if let Ok(n) = std::env::var("WHO") { gives.iter().zip(&files).filter(|(g, _)| g.contains(&format!("n{n}"))).take(12).for_each(|(_, f)| eprintln!("  makes {n}: {}", f.1)) }
    let mut key = HashMap::<&str, usize>::new();
    for g in gives.iter().flatten().filter(|g| tails(&g[1..]).any(|t| want.contains(t))) { let n = key.len(); key.entry(g).or_insert(n); }
    let wide = key.len() / 64 + 1;
    // with everything below
    let (mut miss, mut missing) = (HashSet::<usize>::new(), HashSet::<String>::new());
    let below: Vec<Vec<usize>> = read.iter().enumerate().map(|(i, f)| f.imports.iter().filter_map(|m| { let r = at.get(m).copied(); if r.is_none() && i < ours { miss.insert(i); missing.insert(m.clone()); } r }).filter(|&j| j != i).collect()).collect();
    let mut sees: Vec<Option<Vec<u64>>> = vec![None; files.len()]; // of the imports, without the file itself
    let mut all: Vec<Option<Vec<u64>>> = vec![None; files.len()];
    let mut on = vec![false; files.len()];
    for top in 0..files.len() {
        let mut todo = vec![(top, false)];
        while let Some((i, ready)) = todo.pop() {
            if all[i].is_some() { continue }
            if !ready {
                if on[i] { eprintln!("a circle of imports at {}", files[i].1); std::process::exit(2) }
                on[i] = true;
                todo.push((i, true));
                todo.extend(below[i].iter().filter(|&&j| all[j].is_none()).map(|&j| (j, false)));
                continue
            }
            let mut b = vec![0u64; wide];
            for &j in &below[i] { all[j].as_ref().unwrap().iter().zip(&mut b).for_each(|(x, y)| *y |= x) }
            if i < ours { sees[i] = Some(b.clone()) }
            for g in &gives[i] { if let Some(k) = key.get(&g[..]) { b[k / 64] |= 1 << (k % 64) } }
            all[i] = Some(b);
        }
    }
    let nums: Vec<usize> = (0..ours).collect();
    let anywhere = |k: &str| key.contains_key(k);
    let counts = [const { AtomicUsize::new(0) }; 2];
    let found: Vec<Vec<(u32, &str, String)>> = par(&nums, |_, &i| {
        let (sees, mut own, mut w, mut out) = (sees[i].as_ref().unwrap(), HashSet::<String>::new(), Walk::default(), vec![]);
        for e in &read[i].evs {
            w.step(e, &mut |n, c| { own.insert(format!("{c}{n}")); });
            let has = |own: &HashSet<String>, c: char, n: &str| { let k = format!("{c}{n}"); own.contains(&k) || key.get(&k[..]).is_some_and(|k| sees[k / 64] >> (k % 64) & 1 == 1) };
            match e {
                Ev::Quoted { names, within } => if *within { w.temp.extend(names.iter().cloned()) } else { w.opens.extend(names.iter().cloned()) },
                Ev::Open { line, simple, scoped, within, names, ids, export } => {
                    for n in names {
                        counts[0].fetch_add(1, Ordering::Relaxed);
                        let hits = |c: char| -> Vec<String> {
                            let (cur, mut r) = (w.cur(), vec![]);
                            let bare = n.trim_start_matches("_root_.");
                            let mut p = &cur[..];
                            loop {
                                let f = if p.is_empty() { bare.to_string() } else { format!("{p}.{n}") };
                                if has(&own, c, &f) { r.push(f); break }
                                if p.is_empty() { break }
                                p = p.rsplit_once('.').map_or("", |x| x.0);
                            }
                            for o in w.opens.iter().chain(&w.temp) { let f = format!("{o}.{n}"); if has(&own, c, &f) && !r.contains(&f) { r.push(f) } }
                            r
                        };
                        let mut nss = hits('n');
                        if nss.is_empty() {
                            nss = hits('m');
                            // S.mk.inj: a constructor is one too
                            if n.rsplit_once('.').is_some_and(|(s, _)| has(&own, 't', s.trim_start_matches("_root_.")) || has(&own, 't', &w.full(s))) { continue }
                            let bare = n.trim_start_matches("_root_.");
                            let class = if !nss.is_empty() { "unknown namespace (a def or theorem has that name)" } else if anywhere(&format!("n{bare}")) { "unknown namespace (others have it, not below)" } else { "unknown namespace" };
                            out.push((*line, class, format!("{}{n}", if *export { "export " } else { "" })));
                        }
                        for id in ids {
                            counts[1].fetch_add(1, Ordering::Relaxed);
                            let ok = |x: &String| has(&own, '=', &format!("{x}.{id}")) || has(&own, 'n', &format!("{x}.{id}")) || has(&own, 't', x) || tails(id).count() > 1 && has(&own, 'n', &format!("{x}.{}", id.rsplit_once('.').unwrap().0));
                            if !nss.is_empty() && !nss.iter().any(ok) { out.push((*line, "unknown name", format!("{} ({id})", nss.join(" ")))) }
                        }
                        if *simple && !*scoped && !*export { if *within { w.temp.extend(nss) } else { w.opens.extend(nss) } }
                    }
                }
                _ => {}
            }
        }
        out
    });
    let (mut sure, brackets) = (0, std::env::var("NAMES").is_ok());
    for (i, l) in found.iter().enumerate() {
        for (n, class, what) in l.iter().filter(|x| brackets || x.1 != "unknown name") {
            sure += 1;
            println!("{}:{n}\t{}{class}\t{what}", files[i].1, if miss.contains(&i) { "(an import is missing) " } else { "" });
        }
    }
    eprintln!("{ours} files, {} of packages, {} namespaces and {} names in brackets asked for; {sure} wrong; {} files with an import that is not there ({} modules)", files.len() - ours,
        counts[0].load(Ordering::Relaxed), counts[1].load(Ordering::Relaxed), miss.len(), missing.len());
    if std::env::var("MISSING").is_ok() { missing.iter().take(20).for_each(|m| eprintln!("  not there: {m}")) }
    std::process::exit((sure > 0) as i32)
}
