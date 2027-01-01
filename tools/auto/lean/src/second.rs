//! Second names that nobody can ask for. `export N (a)` in the namespace M makes M.a a second name of N.a, no more: Lean keeps a list of such pairs, and reads
//! it at two places only (ResolveName.lean: `resolveQualifiedName`, `resolveGlobalName`), each time with one full name. If no lookup can ask for M.a, every
//! lookup ends as before without the pair; the same if an earlier line gives the same pair already (`addAliasEntry` skips it).
//! What a word can ask for: Q.w, Q.w', .. for w and its beginnings w' before a dot; Q: nothing, or a namespace that the file names or opens anywhere.
//! Behind a dot, `x.a` asks for every second name that ends so. In `open X (a)` and `export X (a)`: Q.X.a. Read more rather than less.
//! Not certain, so it stays: a second name for something private (the same text is another name in another file), if only a repeat speaks for it.
use crate::{hollow, loadorder::header, opens::{self, Given, commands, plain}, outside::in_parts, text::{blank, blanked, without_hollow}};
use auto_general::Res;
use std::{collections::{BTreeMap, BTreeSet, HashMap, HashSet}, fs, ops::Range};

/// One word of such a command.
struct Item {
    file: usize,
    /// Of the command.
    at: usize,
    word: Range<usize>,
    /// The second name, as a number of `Names`, and what it stands for as it is written.
    name: u32,
    target: String,
    /// The target is a full name, so the same text means the same wherever it stands.
    full: bool,
}

/// As Lean reads a name: `isIdFirst`, `isIdRest`.
fn is_name(c: char) -> bool {
    let n = c as u32;
    c.is_ascii_alphanumeric() || "_'!?«».".contains(c)
        || (0x3b1..=0x3c9).contains(&n) && n != 0x3bb || (0x391..=0x3a9).contains(&n) && n != 0x3a0 && n != 0x3a3 || (0x3ca..=0x3fb).contains(&n)
        || (0x1f00..=0x1ffe).contains(&n) || (0x2100..=0x214f).contains(&n) || (0x1d49c..=0x1d59f).contains(&n)
        || (0xc0..=0x17f).contains(&n) && n != 0xd7 && n != 0xf7 || (0x2080..=0x2089).contains(&n) || (0x2090..=0x209c).contains(&n)
        || (0x1d62..=0x1d6a).contains(&n) || n == 0x2c7c
}

/// Every name in a text with its place; a dot in front stays.
fn names(code: &str) -> impl Iterator<Item = (usize, &str)> {
    let at = |t: &str| t.as_ptr() as usize - code.as_ptr() as usize;
    code.split(|c| !is_name(c)).map(|t| t.trim_start_matches(|c: char| c.is_ascii_digit())).filter(|t| !t.trim_matches('.').is_empty()).map(move |t| (at(t), t))
}

/// The words of `:= by ..` in the type of a hypothesis or in a structure: Lean runs them where the thing is used, not here.
fn later(code: &str, out: &mut HashSet<String>) {
    let (mut inside, mut deep) = (false, None::<usize>);
    for l in code.lines() {
        let far = l.len() - l.trim_start().len();
        if let Some(d) = deep && !l.trim().is_empty() {
            if far > d { names(l).for_each(|t| last_words(t.1, out)) } else { deep = None }
        }
        if far == 0 && !l.is_empty() && !l.starts_with([')', '}']) {
            inside = crate::text::words(l).any(|w| matches!(w.1, "structure" | "class"));
        }
        for (i, _) in l.match_indices(":= by") {
            let open = l[..i].chars().fold(0i32, |n, c| n + "({[⦃".contains(c) as i32 - ")}]⦄".contains(c) as i32);
            if inside || open > 0 {
                names(&l[i + 5..]).for_each(|t| last_words(t.1, out));
                deep = Some(far);
            }
        }
        // `by` below the line of the `:=`
        if inside && l.trim_end().ends_with(":=") { deep = Some(far) }
    }
}

fn last_words(t: &str, out: &mut HashSet<String>) {
    t.split('.').filter(|c| !c.is_empty()).for_each(|c| _ = out.insert(c.to_string()));
}

/// The numbers of the second names, by their last part.
#[derive(Default)]
struct Names {
    all: Vec<String>,
    numbers: HashMap<String, u32>,
    last: HashMap<String, Vec<u32>>,
}

impl Names {
    fn number(&mut self, n: String) -> u32 {
        if let Some(&k) = self.numbers.get(&n) { return k }
        let k = self.all.len() as u32;
        self.last.entry(n.rsplit('.').next().unwrap_or("").to_string()).or_default().push(k);
        self.numbers.insert(n.clone(), k);
        self.all.push(n);
        k
    }
}

/// What the words of a text ask for: the second name; if the word stands in an `export`, also its place and that of the command.
/// Read coarsely, as a name taken for unused must be unused in any reading: words in strings count, every namespace of the file and all it opens
/// stand around every word, and behind a dot (`x.a`) every second name with that last part is asked for, whatever its parent is.
fn asked(text: &str, names_: &Names) -> Vec<(u32, usize, Option<usize>)> {
    let (code, bare, mut out) = (blanked(text, false), blank(text), HashSet::new());
    let all = commands(text, &bare);
    let mut spaces: HashSet<&str> = HashSet::new();
    for (i, w) in crate::text::words(&code).filter(|w| w.1.starts_with("open") || w.1.starts_with("p2m_open") || w.1 == "namespace") {
        let rest = &code[i + w.len()..];
        // an `open` may go on in the next line
        let two = rest.match_indices('\n').nth(1).map_or(rest.len(), |n| n.0);
        for (_, s) in names(&rest[..two]) {
            let s = s.trim_start_matches("_root_.").trim_end_matches('.');
            spaces.extend(s.match_indices('.').map(|x| &s[..x.0]).chain([s]).filter(|_| w == "namespace"));
            spaces.insert(s);
            if w == "namespace" { break }
        }
    }
    let near = |q: &str| q.is_empty() || spaces.iter().any(|s| crate::text::ends(q, s));
    let mut next = all.iter().peekable();
    for (place, t) in names(&code) {
        while next.peek().is_some_and(|c| c.at.end <= place) { next.next(); }
        let (mut before, mut of) = (String::new(), None);
        if let Some(c) = next.peek().filter(|c| c.at.contains(&place)) {
            if matches!(c.word, "p2m_export" | "p2m_alias") { continue }
            if let Some(s) = c.parts.iter().position(|p| matches!(p.1, "(" | "hiding" | "renaming")).filter(|&s| s > 0 && place > c.parts[s].0) {
                before = plain(c.parts[s - 1].1).to_string() + ".";
                if c.word == "export" { of = Some(c.at.start) }
            }
        }
        let t = t.trim_start_matches("_root_.").replace(['«', '»'], "");
        let mut ends: Vec<usize> = t.match_indices('.').map(|x| x.0).collect();
        ends.push(t.len());
        let mut from = 0;
        for e in ends {
            let (part, field) = (&t[from..e], from > 0);
            from = e + 1;
            for w in [part, part.trim_end_matches(['!', '?'])].iter().take(1 + part.ends_with(['!', '?']) as usize) {
                for &k in names_.last.get(*w).into_iter().flatten() {
                    // a word of an `export X (a)`: as X.a, and as it stands
                    let whole = [format!("{before}{}{w}", &t[..e - part.len()]), t[..e - part.len()].to_string() + w];
                    let hit = field || whole.iter().any(|h| names_.all[k as usize].strip_suffix(h.trim_start_matches('.')).is_some_and(|q| q.is_empty() || q.ends_with('.') && near(q.trim_end_matches('.'))));
                    if hit { out.insert((k, of.map_or(0, |_| place), of)); }
                }
            }
        }
    }
    out.into_iter().collect()
}

/// The text without these words; what stands empty then goes too. None: a command is not read as it should be.
fn without(text: &str, words: &[Range<usize>], opened: &BTreeSet<String>) -> Option<String> {
    let (code, mut new) = (blank(text), text.to_string());
    let dead: HashSet<usize> = words.iter().map(|w| w.start).collect();
    let mut done = 0;
    for c in commands(text, &code).iter().rev().filter(|c| c.word.starts_with("p2m_") || c.word == "export") {
        let split = if c.word == "export" { 2 } else { 1 };
        let mine: Vec<&(usize, &str)> = c.parts.iter().skip(split).filter(|p| p.1 != ")").collect();
        let stay: Vec<&str> = mine.iter().filter(|p| !dead.contains(&p.0)).map(|p| p.1).collect();
        if stay.len() == mine.len() { continue }
        done += mine.len() - stay.len();
        if stay.is_empty() {
            let from = text[..c.at.start].rfind('\n').map_or(0, |n| n + 1);
            let to = text[c.at.end..].find('\n').map_or(text.len(), |n| c.at.end + n + 1);
            if !text[from..c.at.start].trim().is_empty() || !text[c.at.end..to].trim().is_empty() { return None }
            new.replace_range(from..to, "");
        } else {
            let (a, b) = (mine[0].0, mine[mine.len() - 1]);
            if c.word == "export" && text[a..b.0].contains("--") { return None }
            new.replace_range(a..b.0 + b.1.len(), &stay.join(" "));
        }
    }
    (done == words.len()).then(|| without_hollow(&new, opened))
}

/// `namespace X p2m_export "N" "a" end X` on one line, closed on it: one line for each command, as they are read by lines. SEAM marks where; `joined` undoes it.
const SEAM: &str = " \t \t\n";
fn seamed(text: &str) -> String {
    let parts = |l: &str| -> Option<Vec<String>> {
        let (mut rest, mut out, mut open) = (l.trim_end(), vec![], vec![]);
        while !rest.is_empty() {
            let end = match rest.split_whitespace().next()? {
                w @ ("namespace" | "end") => {
                    let from = w.len() + 1;
                    let to = from + rest.get(from..)?.find(' ').unwrap_or(rest.len() - from);
                    let mut name = &rest[from..to];
                    if w == "namespace" { open.push(name) } else {
                        // `end A.B` can close two at once
                        while !name.is_empty() {
                            let n = open.pop()?;
                            out.push(format!("end {n}"));
                            name = name.strip_suffix(n)?;
                            if !name.is_empty() { name = name.strip_suffix('.')? }
                        }
                    }
                    to
                }
                "p2m_export" => rest.match_indices('"').nth(3)?.0 + 1,
                "export" => rest.find(')')? + 1,
                _ => return None,
            };
            if !rest.starts_with("end ") { out.push(rest[..end].to_string()) }
            rest = rest[end..].trim_start();
            if open.is_empty() && !rest.is_empty() { return None }
        }
        (open.is_empty() && out.len() > 1).then_some(out)
    };
    text.split_inclusive('\n').map(|l| {
        let cut = if l.starts_with("namespace ") { parts(l) } else { None };
        cut.map_or(l.to_string(), |p| p.join(SEAM) + &l[l.trim_end().len()..])
    }).collect()
}

fn joined(text: &str) -> String {
    text.replace(SEAM, " ")
}

pub fn code_lines(text: &str) -> usize {
    blank(text).lines().filter(|l| !l.trim().is_empty()).count()
}

/// `auto second TREE OUT SOURCES..`: OUT/items.tsv (each second name and why it goes or stays), OUT/files.tsv, and OUT/new/ with the changed texts.
pub fn command(top: &str, out: &str, below: &[String]) -> Res {
    let mut files = hollow::files(top)?;
    for f in files.iter_mut().filter(|f| f.2.contains("export ")) {
        if f.2.contains(SEAM) { return Err(format!("{}: a line ends in the blanks that mark a cut line", f.1).into()) }
        f.2 = seamed(&f.2);
    }
    let index: HashMap<&str, usize> = files.iter().enumerate().map(|(i, f)| (f.0.as_str(), i)).collect();
    let heads = in_parts(&files, |f| Ok(header(&f.2)))?;
    let imports: Vec<Vec<usize>> = heads.iter().map(|h| h.1.iter().filter_map(|i| index.get(i.name.as_str())).copied().collect()).collect();
    // imports first
    let (mut order, mut state) = (vec![], vec![0u8; files.len()]);
    for f in 0..files.len() {
        let mut todo = vec![(f, 0)];
        while let Some((x, k)) = todo.pop() {
            if k == 0 && state[x] > 0 { continue }
            state[x] = 1;
            match imports[x].get(k) {
                Some(&i) => { todo.push((x, k + 1)); todo.push((i, 0)) }
                None => order.push(x),
            }
        }
    }
    // the second names
    let raw = in_parts(&files.iter().enumerate().collect::<Vec<_>>(), |&(n, f)| {
        let mut mine = vec![];
        if !["export", "p2m_alias"].iter().any(|w| f.2.contains(w)) { return Ok(mine) }
        let code = blank(&f.2);
        let (mut given, mut at, all) = (Given::default(), 0, commands(&f.2, &code));
        let mut next = all.iter().peekable();
        for (line, raw) in code.split_inclusive('\n').zip(f.2.split_inclusive('\n')) {
            at += line.len();
            given.line(line.trim_end_matches('\n'), raw);
            while let Some(c) = next.next_if(|c| c.at.start < at) {
                let around = given.around();
                let inner = |w: &str| if around.is_empty() { w.to_string() } else { format!("{around}.{w}") };
                let mut put = |p: &(usize, &str), name: String, target: String, full| mine.push((name.replace(['«', '»'], ""), Item { file: n, at: c.at.start, word: p.0..p.0 + p.1.len(), name: 0, target, full }));
                match c.word {
                    "export" if c.parts.get(1).is_some_and(|p| p.1 == "(") => c.parts[2..].iter().filter(|p| p.1 != ")").for_each(|p| {
                        put(p, inner(p.1), format!("{}.{}", plain(c.parts[0].1), p.1), c.parts[0].1.starts_with("_root_."))
                    }),
                    "p2m_export" => c.parts[1..].iter().for_each(|p| put(p, inner(p.1), format!("{}.{}", c.parts[0].1, p.1), true)),
                    "p2m_alias" if c.parts.len() == 2 => put(&c.parts[1], c.parts[0].1.to_string(), c.parts[1].1.to_string(), true),
                    _ => {}
                }
            }
        }
        Ok(mine)
    })?;
    let (mut all, mut items) = (Names::default(), vec![]);
    for (n, mut i) in raw.into_iter().flatten() {
        i.name = all.number(n);
        items.push(i);
    }
    // words that run elsewhere, also those of the libraries
    let mut paths = vec![];
    below.iter().for_each(|r| opens::below(r, &mut paths));
    let mut found: Vec<HashSet<String>> = in_parts(&files.chunks(2000).collect::<Vec<_>>(), |p| { let mut x = Default::default(); p.iter().for_each(|f| later(&blank(&f.2), &mut x)); Ok(x) })?;
    found.extend(in_parts(&paths.chunks(500).collect::<Vec<_>>(), |p| { let mut x = Default::default(); p.iter().for_each(|f| later(&blank(&fs::read_to_string(f).unwrap_or_default()), &mut x)); Ok(x) })?);
    let far: HashSet<String> = found.into_iter().flatten().collect();
    let asks = in_parts(&files, |f| Ok(asked(&f.2, &all)))?;
    eprintln!("{} files, {} library files, {} second names in {} places, {} words that run elsewhere", files.len(), paths.len(), all.all.len(), items.len(), far.len());
    // the same pair before
    let private: HashSet<String> = in_parts(&files, |f| { let mut g = Given::default(); if f.2.contains("private") { blank(&f.2).lines().zip(f.2.lines()).for_each(|(l, r)| g.line(l, r)) } Ok(g.private) })?.into_iter().flatten().collect();
    let mut why: Vec<&str> = vec![""; items.len()];
    let mut by_file: HashMap<usize, Vec<usize>> = HashMap::new();
    items.iter().enumerate().for_each(|(i, x)| by_file.entry(x.file).or_default().push(i));
    // `p2m_export` and `p2m_alias` say nothing if the target is not there yet: such a line gives nothing, a later one does
    let quoted = |i: usize| !files[items[i].file].2[items[i].at..].starts_with("export");
    let wanted: HashSet<&str> = (0..items.len()).filter(|&i| quoted(i)).map(|i| items[i].target.as_str()).collect();
    let made = in_parts(&files, |f| {
        let (code, mut g, mut at, mut out) = (blank(&f.2), Given::default(), 0, vec![]);
        for (l, r) in code.split_inclusive('\n').zip(f.2.split_inclusive('\n')) {
            g.line(l.trim_end_matches('\n'), r);
            at += l.len();
            g.new.drain(..).filter(|n| wanted.contains(n.as_str())).for_each(|n| out.push((n, at)));
        }
        Ok(out)
    })?;
    let mut pairs: HashMap<(u32, &str), Vec<usize>> = HashMap::new();
    items.iter().enumerate().filter(|x| x.1.full && !private.contains(&x.1.target)).for_each(|(i, x)| pairs.entry((x.name, &x.target)).or_default().push(i));
    let mut many: Vec<&Vec<usize>> = pairs.values().filter(|v| v.len() > 1).collect();
    many.sort();
    for part in many.chunks(4096) {
        let mut has = vec![[[0u64; 64]; 2]; files.len()]; // the pair, the declaration
        let (mut own, mut of) = (HashMap::<usize, Vec<(usize, usize)>>::new(), HashMap::<&str, Vec<usize>>::new());
        for (b, v) in part.iter().enumerate() {
            v.iter().for_each(|&i| own.entry(items[i].file).or_default().push((i, b)));
            of.entry(&items[v[0]].target).or_default().push(b);
        }
        for &f in &order {
            let mut bits = [[0u64; 64]; 2];
            if !heads[f].0 { for &i in &imports[f] { (0..64).for_each(|k| { bits[0][k] |= has[i][0][k]; bits[1][k] |= has[i][1][k] }) } }
            let before = bits[0];
            let is = |b: &[u64; 64], i: usize| b[i / 64] >> (i % 64) & 1 == 1;
            let mut mine = own.remove(&f).unwrap_or_default();
            mine.sort();
            for (i, b) in mine {
                if is(&bits[0], b) { why[i] = if is(&before, b) { "an import gives it" } else { "again in this file" } }
                let real = !quoted(i) || is(&bits[1], b) || made[f].iter().any(|m| m.0 == items[i].target && m.1 <= items[i].at);
                if real { bits[0][b / 64] |= 1 << (b % 64) }
            }
            for m in &made[f] { for &b in of.get(m.0.as_str()).into_iter().flatten() { bits[1][b / 64] |= 1 << (b % 64) } }
            if !heads[f].0 { has[f] = bits }
        }
    }
    // nobody asks: all go but those that a word asks for; a line that comes back can ask for more
    let elsewhere: Vec<bool> = all.all.iter().map(|n| far.contains(n.rsplit('.').next().unwrap_or(""))).collect();
    let mut askers: HashMap<u32, Vec<(usize, usize, Option<usize>)>> = HashMap::new();
    asks.iter().enumerate().for_each(|(f, v)| v.iter().for_each(|x| askers.entry(x.0).or_default().push((f, x.1, x.2))));
    for (i, x) in items.iter().enumerate() {
        if why[i].is_empty() && !elsewhere[x.name as usize] { why[i] = "nobody asks" }
    }
    loop {
        let stays: HashSet<(usize, usize)> = items.iter().zip(&why).filter(|x| x.1.is_empty()).map(|x| (x.0.file, x.0.word.start)).collect();
        let mut open: BTreeMap<u32, Vec<usize>> = BTreeMap::new();
        items.iter().enumerate().filter(|x| why[x.0] == "nobody asks").for_each(|(i, x)| open.entry(x.name).or_default().push(i));
        let (open, mut n): (Vec<_>, usize) = (open.into_iter().collect(), 0);
        for part in open.chunks(4096) {
            let mut need = vec![[0u64; 64]; files.len()];
            for (b, (name, _)) in part.iter().enumerate() {
                for &(f, place, of) in askers.get(name).into_iter().flatten() {
                    if of.is_none() || stays.contains(&(f, place)) { need[f][b / 64] |= 1 << (b % 64) }
                }
            }
            for &f in order.iter().rev() {
                let bits = need[f];
                imports[f].iter().for_each(|&i| (0..64).for_each(|k| need[i][k] |= bits[k]));
            }
            for (b, (_, v)) in part.iter().enumerate() {
                v.iter().filter(|&&i| need[items[i].file][b / 64] >> (b % 64) & 1 == 1).for_each(|&i| { why[i] = ""; n += 1 });
            }
        }
        eprintln!("asked for: {n} more");
        if n == 0 { break }
    }
    // the texts
    let opened: BTreeSet<String> = in_parts(&files, |f| Ok(opens::wanted(&f.2)))?.into_iter().flatten().flat_map(|n| n.split('.').map(String::from).collect::<Vec<_>>()).collect();
    let mut table = String::new();
    let mut count = BTreeMap::<&str, usize>::new();
    for (i, w) in items.iter().zip(&why) {
        let f = &files[i.file];
        *count.entry(if w.is_empty() { "stays" } else { w }).or_default() += 1;
        table += &format!("{}\t{}\t{}\t{}\t{}\n", f.1, joined(&f.2[..i.at]).matches('\n').count() + 1, all.all[i.name as usize], i.target, if !w.is_empty() { w } else if elsewhere[i.name as usize] { "stays: runs elsewhere" } else { "stays: asked" });
    }
    fs::create_dir_all(out)?;
    auto_general::store::text(format!("{out}/items.tsv"), table)?;
    let (mut list, mut sum, mut odd) = (String::new(), 0, 0);
    let mut sorted: Vec<_> = by_file.into_iter().collect();
    sorted.sort();
    for (f, v) in sorted {
        let words: Vec<Range<usize>> = v.iter().filter(|&&i| !why[i].is_empty()).map(|&i| items[i].word.clone()).collect();
        if words.is_empty() { continue }
        let Some(new) = without(&files[f].2, &words, &opened) else { odd += 1; list += &format!("{}\t{}\t?\t?\n", files[f].1, words.len()); continue };
        let new = joined(&new);
        let (a, b) = (code_lines(&joined(&files[f].2)), code_lines(&new));
        sum += a - b;
        list += &format!("{}\t{}\t{}\t{}\n", files[f].1, words.len(), a - b, if hollow::empty(&new) { "declares nothing" } else { "" });
        let path = format!("{out}/new/{}", files[f].1);
        fs::create_dir_all(path.rsplit_once('/').map_or(".", |p| p.0))?;
        auto_general::store::text(path, new)?;
    }
    auto_general::store::text(format!("{out}/files.tsv"), list)?;
    println!("{count:?}; {sum} lines of code go; {odd} files not read");
    Ok(())
}
