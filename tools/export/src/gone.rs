//! The first users of the one order. `unused`: which unused declarations can go, read off the order that the proved checker has accepted, and what must come back
//! together if one of them is put back. `files`: no circle of imports, for a whole tree and for new imports, before anything is edited.
use crate::Res;
use crate::order::{NO, Order, Raw, Rows, ask, certified};
use crate::words::World;
use std::collections::{HashMap, HashSet};
use std::fmt::Write;
use std::path::Path;
use std::time::Instant;

/// Places nobody needs, then the first place of every circle that is still not reached: from these all is reached.
pub fn tops(needs: &Rows, n: usize) -> Vec<u32> {
    let (mut needed, mut seen, mut out) = (vec![false; n], vec![false; n], vec![]);
    (0..n as u32).for_each(|x| needs.of(x).iter().for_each(|&y| needed[y as usize] |= y != x));
    for free in [true, false] {
        for r in 0..n as u32 {
            if seen[r as usize] || free && needed[r as usize] { continue }
            out.push(r);
            seen[r as usize] = true;
            let mut todo = vec![r];
            while let Some(x) = todo.pop() { for &y in needs.of(x) { if !seen[y as usize] { seen[y as usize] = true; todo.push(y); } } }
        }
    }
    out.sort_unstable();
    out
}

/// All that stays, as a graph: the places of the text, then the files. What stays needs what its words can mean, also if that is to go: so a place that the order
/// does not know is needed by nothing that stays, and the checker has looked at every edge.
fn staying(w: &World, stays: &[bool]) -> Raw {
    let (n, nf) = (w.nodes.len(), w.files.len());
    let (mut needs, mut roots) = (vec![vec![]; n + nf], vec![]);
    for (f, &(p, q)) in w.items.iter().enumerate() {
        let light = w.nodes[p as usize].light;
        if !light { roots.push((n + f) as u32); }
        for i in p..q {
            let (x, k) = (&w.nodes[i as usize], i as usize);
            if w.line(k) { needs[n + f].push(i) } else if light { needs[k].push((n + f) as u32) }
            if !w.line(k) && (!x.want || x.weak == 2 || x.weak == 1 && w.heading(k).all(|t| stays[t])) { roots.push(i); }
        }
    }
    for i in 0..n { needs[i].extend(w.of(i).iter().filter(|e| w.missing(e, stays).next().is_none() && e.how > 0).map(|e| e.to)); }
    needs.iter_mut().for_each(|v| { v.sort_unstable(); v.dedup() });
    roots.sort_unstable();
    Raw { needs: Rows::new(needs.into_iter()), roots, weight: (0..n).map(|i| w.lines(i)).chain(vec![0; nf]).collect(), names: vec![] }
}

/// "If all of `of` come back, `to` does": the rules of `World::exact` for what is gone. Places from `n` on are files.
struct Rules { of: Vec<Vec<u32>>, to: Vec<u32>, with: Vec<Vec<u32>> }

impl Rules {
    fn new(w: &World, stays: &[bool]) -> Rules {
        let n = w.nodes.len();
        let mut r = Rules { of: vec![], to: vec![], with: vec![vec![]; n + w.files.len()] };
        let mut add = |mut of: Vec<u32>, to: u32| {
            of.sort_unstable();
            of.dedup();
            if !of.contains(&to) { of.iter().for_each(|&x| r.with[x as usize].push(r.to.len() as u32)); r.of.push(of); r.to.push(to); }
        };
        for (f, &(p, q)) in w.items.iter().enumerate() {
            let asleep = !(p as usize..q as usize).any(|i| stays[i]);
            for i in p..q {
                let k = i as usize;
                if asleep { if w.line(k) { add(vec![(n + f) as u32], i) } else { add(vec![i], (n + f) as u32) } }
                if !w.line(k) && !stays[k] && w.nodes[k].weak == 1 { add(w.heading(k).filter(|&t| !stays[t]).map(|t| t as u32).collect(), i) }
                for e in w.of(k).iter().filter(|e| e.how > 0 && !stays[e.to as usize]) { add(w.missing(e, stays).map(|t| t as u32).chain((!stays[k]).then_some(i)).collect(), e.to) }
            }
        }
        r
    }

    /// `x` and all that comes back with it. `had`: how many of a rule's places are there, all 0 before and after.
    fn back(&self, x: &[u32], had: &mut [u32], seen: &mut [bool]) -> Vec<u32> {
        let (mut out, mut k) = (x.to_vec(), 0);
        x.iter().for_each(|&x| seen[x as usize] = true);
        while k < out.len() {
            for &r in &self.with[out[k] as usize] {
                had[r as usize] += 1;
                let y = self.to[r as usize];
                if had[r as usize] as usize == self.of[r as usize].len() && !seen[y as usize] { seen[y as usize] = true; out.push(y); }
            }
            k += 1;
        }
        out.iter().for_each(|&y| { seen[y as usize] = false; self.with[y as usize].iter().for_each(|&r| had[r as usize] = 0) });
        out
    }
}

/// DUMP: tables of `hold`. OUT/only.tsv what can go, OUT/needs.tsv for each one that goes those that come back with it (`needs` in config.json of `auto`), OUT/groups.tsv.
pub fn unused(dump: &str, list: &str, out: &Path) -> Res {
    let t = Instant::now();
    let say = |s: String| println!("[{:.1} s] {s}", t.elapsed().as_secs_f32());
    ["only.tsv", "needs.tsv", "groups.tsv"].iter().for_each(|f| _ = std::fs::remove_file(out.join(f)));
    let w = World::read(Path::new(dump), list)?;
    let n = w.nodes.len();
    say(format!("read: {n} places of the text, {} edges", w.edges.len()));
    let stays = w.exact(&|_, _| false, &|_| false);
    say(format!("the rules: {:?} declarations and lines go", w.gone(&stays)));
    let raw = staying(&w, &stays);
    let order = certified(&raw, &out.join("work"))?;
    let known: Vec<bool> = order.place[..n].iter().map(|&p| p != NO).collect();
    if let Some(i) = (0..n).find(|&i| known[i] != stays[i]) { return Err(format!("the order and the rules differ, first at {}:{}", w.files[w.nodes[i].file as usize], w.nodes[i].first).into()) }
    say(format!("the order: {:?} go, the same ones", w.gone(&known)));
    drop((raw, order));

    // What comes back together: single steps, then for each one what only several of them together bring back.
    let (rules, gone) = (Rules::new(&w, &stays), (0..n).filter(|&i| w.nodes[i].want && !stays[i]).collect::<Vec<_>>());
    let (mut had, mut seen) = (vec![0; rules.to.len()], vec![false; n + w.files.len()]);
    let mut number = vec![NO; n];
    gone.iter().enumerate().for_each(|(k, &i)| number[i] = k as u32);
    let step = |i: usize| -> Vec<u32> { // through its file and the lines of that
        let (mut v, mut todo, mut been) = (vec![], vec![i as u32], HashSet::from([i as u32]));
        while let Some(x) = todo.pop() { for &r in &rules.with[x as usize] { let y = rules.to[r as usize]; if rules.of[r as usize].len() == 1 && been.insert(y) { if number.get(y as usize).is_some_and(|&k| k != NO) { v.push(number[y as usize]) } else { todo.push(y) } } } }
        v
    };
    let mut rows: Vec<Vec<u32>> = gone.iter().map(|&i| step(i)).collect();
    let single = Rows::new(rows.iter().cloned());
    let (mut groups, mut more, mut been) = (vec![], 0, vec![false; gone.len()]);
    for k in 0..gone.len() {
        let back: Vec<u32> = rules.back(&[gone[k] as u32], &mut had, &mut seen).into_iter().filter_map(|y| number.get(y as usize).copied().filter(|&y| y != NO)).collect();
        let mut by = vec![k as u32];
        been[k] = true;
        let mut at = 0;
        while at < by.len() { for &y in single.of(by[at]) { if !been[y as usize] { been[y as usize] = true; by.push(y); } } at += 1; }
        let new: Vec<u32> = back.iter().copied().filter(|&y| !been[y as usize]).collect();
        by.iter().for_each(|&y| been[y as usize] = false);
        more += new.len();
        rows[k].extend(new);
        rows[k].sort_unstable();
        groups.push(back.len() as u32);
    }
    let needs = Rows::new(rows.into_iter());
    let raw = Raw { roots: tops(&needs, gone.len()), needs, weight: gone.iter().map(|&i| w.lines(i)).collect(), names: vec![] };
    say(format!("what comes back together: {} rules, {} of them need several at once, {more} rows for these", rules.to.len(), rules.of.iter().filter(|o| o.len() > 1).count()));
    let order = certified(&raw, &out.join("work"))?;
    // The finished table against the rules: what the order says comes back is what they say.
    let (mut seen, mut turn, mut size) = (vec![NO; order.size.len()], 0, vec![0u32; order.size.len()]);
    order.place.iter().for_each(|&p| size[p as usize] += 1);
    for k in 0..gone.len() { let g = order.with(order.place[k], &mut seen, turn); turn += 1; let s: u32 = g.iter().map(|&p| size[p as usize]).sum(); if s != groups[k] { return Err(format!("{} brings back {} by the rules and {s} by the table", w.nodes[gone[k]].name, groups[k]).into()) } }

    let show = |i: usize| { let x = &w.nodes[i]; format!("{}\t{}", w.files[x.file as usize], if x.name.is_empty() { format!("line {}", x.first) } else { x.name.clone() }) };
    let (mut only, mut rows, mut table) = (gone.iter().map(|&i| show(i) + "\n").collect::<Vec<_>>(), vec![], String::new());
    for (k, &i) in gone.iter().enumerate() { rows.extend(raw.needs.of(k as u32).iter().filter(|&&y| y != k as u32).map(|&y| format!("{}\t{}\n", show(i), show(gone[y as usize])))); writeln!(table, "{}\t{}\t{}", groups[k], order.alone(order.place[k]), show(i))?; }
    only.sort_unstable();
    rows.sort_unstable();
    std::fs::write(out.join("only.tsv"), only.concat())?;
    std::fs::write(out.join("needs.tsv"), rows.concat())?;
    std::fs::write(out.join("groups.tsv"), table)?;
    let mut sizes = groups.clone();
    sizes.sort_unstable();
    say(format!("needs.tsv: {} rows; one put back brings back {} with itself in the middle, {} at nine of ten, at most {}; alone: {} of {}", rows.len(), sizes.get(sizes.len() / 2).unwrap_or(&0), sizes.get(sizes.len() * 9 / 10).unwrap_or(&0), sizes.last().unwrap_or(&0), sizes.iter().filter(|&&s| s == 1).count(), sizes.len()));
    let _ = std::fs::remove_dir(out.join("work"));
    Ok(())
}

/// The modules a file imports: the first lines, without comments.
fn imports(text: &str) -> Vec<&str> {
    let (mut out, mut deep) = (vec![], 0i64);
    for l in text.lines().map(str::trim) {
        if deep > 0 || l.starts_with("/-") { deep += l.matches("/-").count() as i64 - l.matches("-/").count() as i64; continue }
        if l.is_empty() || l.starts_with("--") || l == "module" || l == "prelude" { continue }
        let mut w = l.split_whitespace().skip_while(|w| matches!(*w, "public" | "private" | "meta"));
        if w.next() != Some("import") { break }
        out.extend(w.find(|x| *x != "all"));
    }
    out
}

fn walk(at: &Path, out: &mut Vec<String>) -> Res {
    for e in std::fs::read_dir(at)? {
        let e = e?;
        let name = e.file_name();
        if e.file_type()?.is_dir() { let own = ["auto", "export"].iter().all(|t| e.path().join(t).join("build.sh").exists()); if name != ".git" && name != ".lake" && !own { walk(&e.path(), out)? } } else if e.path().extension().is_some_and(|x| x == "lean") { out.push(e.path().to_str().ok_or("a file name that is no text")?.into()) }
    }
    Ok(())
}

/// NEW: rows FILE, FILE TO IMPORT. Each alone, then all together: does it make a circle? An error if the tree has one, or if all together do.
pub fn files(root: &str, work: &Path, new: Option<&str>, questions: &[&str]) -> Res {
    let t = Instant::now();
    let mut paths = vec![];
    walk(Path::new(root), &mut paths)?;
    paths.sort_unstable();
    let names: Vec<String> = paths.iter().map(|p| p[root.trim_end_matches('/').len() + 1..].to_string()).collect();
    let module = |f: &str| f.trim_end_matches(".lean").replace('/', ".");
    let of: HashMap<String, u32> = names.iter().enumerate().map(|(i, f)| (module(f), i as u32)).collect();
    let ours: HashSet<&str> = of.keys().map(|m| m.split('.').next().unwrap()).collect();
    let (mut rows, mut lost) = (vec![], 0);
    for p in &paths { let text = std::fs::read_to_string(p)?; let mut v = vec![]; for m in imports(&text) { match of.get(m) { Some(&x) => v.push(x), None => lost += usize::from(ours.contains(m.split('.').next().unwrap())) } } v.sort_unstable(); v.dedup(); rows.push(v); }
    let read = t.elapsed().as_secs_f32();
    let make = |rows: &[Vec<u32>]| { let needs = Rows::new(rows.iter().cloned()); Raw { roots: tops(&needs, rows.len()), needs, weight: vec![1; rows.len()], names: names.clone() } };
    let circles = |o: &Order| -> Vec<Vec<&str>> { let mut by = vec![vec![]; o.size.len()]; o.place.iter().zip(&names).for_each(|(&p, f)| by[p as usize].push(f.as_str())); by.retain(|v| v.len() > 1); by };
    let raw = make(&rows);
    if let Some(x) = (0..rows.len()).find(|&x| rows[x].contains(&(x as u32))) { return Err(format!("circle: {} imports itself", names[x]).into()) }
    let mut order = certified(&raw, work)?;
    let found = circles(&order);
    println!("{} files, {} imports, {} circles; {lost} own imports without a file; read {read:.1} s, all {:.1} s", names.len(), rows.iter().map(Vec::len).sum::<usize>(), found.len(), t.elapsed().as_secs_f32());
    if let Some(c) = found.first() { return Err(format!("circle through {}", c.join(", ")).into()) }
    if let Some(new) = new {
        let t = Instant::now();
        let (text, mut seen, mut bad) = (std::fs::read_to_string(new)?, vec![NO; order.size.len()], 0);
        let file = |f: Option<&str>| f.and_then(|f| of.get(&module(f)).copied()).ok_or_else(|| format!("no such file: {f:?}"));
        for (k, l) in text.lines().enumerate() {
            let mut c = l.split('\t');
            let (a, b) = (file(c.next())?, file(c.next())?);
            if order.rests(order.place[b as usize], order.place[a as usize], &mut seen, k as u32, &mut 0) { bad += 1; println!("circle\t{l}"); }
            rows[a as usize].push(b);
        }
        println!("{} new imports, {bad} of them alone make a circle, {:.3} s", text.lines().count(), t.elapsed().as_secs_f32());
        if bad > 0 { return Err("a new import makes a circle".into()) }
        rows.iter_mut().for_each(|v| { v.sort_unstable(); v.dedup() });
        let all = certified(&make(&rows), work)?;
        if let Some(c) = circles(&all).first() { return Err(format!("the new imports together make a circle: {}", c.join(", ")).into()) }
        println!("all together: no circle");
    }
    ask(&mut order, &raw, questions)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reads_the_first_lines() {
        assert_eq!(imports("/-! a\nimport No\n-/\nmodule\n\npublic import A.B -- x\nmeta import all C\n-- import D\n\ndef x := 1\nimport E\n"), ["A.B", "C"]);
    }

    #[test]
    fn all_is_reached_and_circles_have_one_start() {
        let r = Rows::new([vec![1], vec![2], vec![1], vec![4], vec![3], vec![5]].into_iter());
        assert_eq!(tops(&r, 6), [0, 3, 5]);
    }

    #[test]
    fn several_at_once() {
        // 0 and 1 together bring 2, 2 brings 3 and 0
        let r = Rules { of: vec![vec![0, 1], vec![2], vec![2]], to: vec![2, 3, 0], with: vec![vec![0], vec![0], vec![1, 2], vec![]] };
        let (mut had, mut seen) = (vec![0; 3], vec![false; 4]);
        for _ in 0..2 { assert_eq!(r.back(&[0], &mut had, &mut seen), [0]); assert_eq!(r.back(&[0, 1], &mut had, &mut seen), [0, 1, 2, 3]); assert_eq!(r.back(&[2], &mut had, &mut seen), [2, 3, 0]); }
    }
}
