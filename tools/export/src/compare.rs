//! The source text against the export: what the finished proof does not contain, and which theorems say the same.
use crate::Res;
use crate::git::Repo;
use crate::line::Kind;
use crate::reasons::{Cited, Mentions, Tests, Why, reasons};
use crate::source::{self, Command, Item, SourceFile, in_word};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fmt::Write as _;
use std::path::Path;

pub const THREADS: usize = 4;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Status {
    /// The constant, or one Lean made for it, is in the export.
    Used,
    /// Not in the export, but text that stays names its last name part.
    Named,
    /// Not in the export and named nowhere that stays.
    Free,
    /// Not in the export, which proves nothing for this kind of thing.
    Unclear(&'static str),
}

/// Attributes whose declarations work without a trace in terms, or stand for others with names of their own.
const SILENT: [(&str, &str); 19] = [
    ("to_additive", "makes others"), ("reassoc", "makes others"), ("elementwise", "makes others"), ("mk_iff", "makes others"), ("simps", "makes others"), ("instance", "instance"),
    ("simproc", "metaprogram"), ("tactic", "metaprogram"), ("macro", "metaprogram"), ("term_elab", "metaprogram"), ("command_elab", "metaprogram"), ("app_unexpander", "metaprogram"),
    ("delab", "metaprogram"), ("app_delab", "metaprogram"), ("command_parser", "metaprogram"), ("term_parser", "metaprogram"), ("norm_num", "metaprogram"), ("positivity", "metaprogram"), ("defeq", "by definition"),
];

fn unclear(item: &Item) -> Option<&'static str> {
    let first = |a: &str| a.split(|c: char| !in_word(c)).find(|w| !w.is_empty() && !matches!(*w, "local" | "scoped")).unwrap_or("").to_string();
    match item.command {
        Command::Example => Some("example"),
        Command::Instance if item.names.is_empty() => Some("instance without name"),
        Command::Instance => Some("instance"),
        // Without an attribute `simp` and `dsimp` use it only where the text names it, like any other theorem.
        _ if item.by_definition && !item.attributes.is_empty() => Some("by definition"),
        _ => item.attributes.iter().flat_map(|a| a.split(',')).find_map(|a| SILENT.iter().find(|s| s.0 == first(a)).map(|s| s.1)),
    }
}

pub fn sources(repo: &str, revision: &str) -> Res<Vec<SourceFile>> {
    let repo = Repo { dir: repo.into() };
    repo.read(&repo.files(revision)?, THREADS, |path, text| source::read(path, text))
}

/// Every declaration the text reader finds, to check it against compiled files.
pub fn dump(repo: &str, revision: &str, prefix: &str) -> Res {
    let mut out = String::new();
    for f in sources(repo, revision)?.iter().filter(|f| f.path.starts_with(prefix)) {
        for i in &f.items {
            if !matches!(i.command, Command::Context) {
                writeln!(out, "{}\t{}\t{}\t{:?}\t{}\t{}\t{}", f.module, i.first_line, i.last_line, i.command, i.names.join(" "), i.private, i.by_definition)?;
            }
        }
    }
    print!("{out}");
    Ok(())
}

/// Number of a file and of an item in it.
pub type Place = (u32, u32);

pub struct Names<'a> {
    pub public: HashMap<&'a str, Place>,
    pub private: HashMap<(&'a str, &'a str), Place>,
    /// Names that several files declare which are never imported together: the export has one of them and does not say which. Used is then each.
    pub twins: HashMap<&'a str, Vec<Place>>,
}

impl<'a> Names<'a> {
    /// And how many names are given twice.
    pub fn read(files: &'a [SourceFile]) -> (Names<'a>, u32) {
        let mut names = Names { public: HashMap::new(), private: HashMap::new(), twins: HashMap::new() };
        let mut twice = 0;
        for (f, file) in files.iter().enumerate() {
            for (i, item) in file.items.iter().enumerate() {
                for name in &item.names {
                    let place = (f as u32, i as u32);
                    let old = if item.private { names.private.insert((&file.module, name), place) } else { names.public.insert(name, place) };
                    twice += u32::from(old.is_some());
                    if let Some(old) = old.filter(|_| !item.private) {
                        names.twins.entry(name).or_insert_with(|| vec![old]).push(place);
                    }
                }
            }
        }
        (names, twice)
    }

    /// The source declaration a constant belongs to, and whether it is that declaration itself.
    pub fn owner(&self, constant: &str) -> Option<(Place, bool)> {
        let (module, name) = match constant.strip_prefix("_private.").and_then(|r| r.split_once(".0.")) {
            Some((module, name)) => (Some(module), name),
            None => (None, constant),
        };
        let mut part = name;
        loop {
            let found = module.and_then(|m| self.private.get(&(m, part))).or_else(|| self.public.get(part));
            if let Some(&place) = found {
                return Some((place, part.len() == name.len()));
            }
            part = part.rsplit_once('.')?.0;
        }
    }
}

/// For each file the files it sees through its imports, itself included, as bits.
pub struct Sees {
    pub width: usize,
    pub bits: Vec<u64>,
}

impl Sees {
    pub fn new(files: &[SourceFile]) -> Res<Sees> {
        let of: HashMap<&str, usize> = files.iter().enumerate().map(|(i, f)| (f.module.as_str(), i)).collect();
        let width = files.len().div_ceil(64);
        let mut sees = Sees { width, bits: vec![0; width * files.len()] };
        let mut done = vec![false; files.len()];
        for root in 0..files.len() {
            let mut stack = vec![(root, false)];
            while let Some((f, ready)) = stack.pop() {
                if done[f] {
                    continue;
                }
                let imports = files[f].imports.iter().filter_map(|m| of.get(m.as_str()).copied());
                if ready {
                    done[f] = true;
                    sees.bits[f * width + f / 64] |= 1 << (f % 64);
                    for g in imports {
                        if !done[g] {
                            return Err(format!("{} imports itself", files[f].module).into());
                        }
                        for w in 0..width {
                            sees.bits[f * width + w] |= sees.bits[g * width + w];
                        }
                    }
                } else {
                    stack.push((f, true));
                    stack.extend(imports.filter(|&g| !done[g]).map(|g| (g, false)));
                }
            }
        }
        Ok(sees)
    }

    pub fn has(&self, f: u32, g: u32) -> bool {
        self.bits[f as usize * self.width + g as usize / 64] >> (g % 64) & 1 == 1
    }
}

fn words(file: &SourceFile, item: &Item, wanted: &HashMap<&str, u32>) -> Vec<u32> {
    // The names a `p2m_export` lists stand in strings: `drop` takes them out with the declaration.
    let text = &file.code[item.start..item.end];
    let mut out: Vec<u32> = text.split(|c| !in_word(c)).filter_map(|w| wanted.get(w).copied()).collect();
    out.sort_unstable();
    out.dedup();
    out
}

pub fn last_part(name: &str) -> &str {
    name.rsplit('.').next().unwrap_or(name)
}

pub struct Tree {
    pub files: Vec<SourceFile>,
    pub status: Vec<Vec<Status>>,
    pub block: Vec<usize>,
    pub blocks: Vec<String>,
}

impl Tree {
    fn lines(&self, (f, i): Place) -> u64 {
        let item = &self.files[f as usize].items[i as usize];
        u64::from(item.last_line - item.first_line) + 1
    }

    /// Splits what is not in the export into named by text that stays, and free. Conservative: the last name part anywhere in a file that sees the
    /// declaration counts, whatever it means there.
    fn follow_text(&mut self, sees: &Sees) {
        let files = &self.files;
        let mut wanted: HashMap<&str, u32> = HashMap::new();
        let mut by_word: Vec<Vec<Place>> = vec![];
        for (f, file) in files.iter().enumerate() {
            for (i, item) in file.items.iter().enumerate().filter(|&(i, _)| self.status[f][i] == Status::Free) {
                for name in &item.names {
                    let n = *wanted.entry(last_part(name)).or_insert(by_word.len() as u32);
                    if n as usize == by_word.len() {
                        by_word.push(vec![]);
                    }
                    by_word[n as usize].push((f as u32, i as u32));
                }
            }
        }
        let size = files.len().div_ceil(THREADS);
        let words: Vec<Vec<Vec<u32>>> = std::thread::scope(|scope| {
            let running: Vec<_> = files.chunks(size).map(|part| scope.spawn(|| part.iter().map(|f| f.items.iter().map(|i| words(f, i, &wanted)).collect()).collect::<Vec<_>>())).collect();
            running.into_iter().flat_map(|t| t.join().expect("a counting thread does not panic")).collect()
        });
        // Text that stays: used and unclear declarations, notation and the like; the context of a file once anything in it stays.
        let mut stack: Vec<Place> = vec![];
        let mut alive = vec![false; files.len()];
        let mut stay = |f: u32, i: u32, stack: &mut Vec<Place>| {
            stack.push((f, i));
            if !std::mem::replace(&mut alive[f as usize], true) {
                stack.extend(files[f as usize].items.iter().enumerate().filter(|(_, i)| i.command == Command::Context).map(|(j, _)| (f, j as u32)));
            }
        };
        for (f, file) in files.iter().enumerate() {
            let declares = file.items.iter().any(|i| i.command != Command::Context);
            for (i, item) in file.items.iter().enumerate() {
                if self.status[f][i] != Status::Free && (item.command != Command::Context || !declares) {
                    stay(f as u32, i as u32, &mut stack);
                }
            }
        }
        let mut done: HashSet<(u32, u32)> = HashSet::new();
        while let Some((f, i)) = stack.pop() {
            for &w in &words[f as usize][i as usize] {
                if !done.insert((f, w)) {
                    continue;
                }
                for &(g, j) in &by_word[w as usize] {
                    let item = &files[g as usize].items[j as usize];
                    if self.status[g as usize][j as usize] == Status::Free && (g == f || !item.private && sees.has(f, g)) {
                        self.status[g as usize][j as usize] = Status::Named;
                        stay(g, j, &mut stack);
                    }
                }
            }
        }
    }
}

fn blocks(files: &[SourceFile], table: &str) -> Res<(Vec<String>, Vec<usize>)> {
    let names: Vec<String> = std::fs::read_to_string(table)?.lines().skip(1).filter_map(|l| l.split('\t').next()).map(str::to_string).collect();
    let mut prefixes: Vec<(&str, usize)> = names.iter().enumerate().map(|(i, n)| (n.strip_suffix("(rest)").unwrap_or(n).trim_end_matches('.'), i)).collect();
    prefixes.sort_by_key(|p| std::cmp::Reverse(p.0.len()));
    let find = |module: &str| prefixes.iter().find(|(p, _)| p.is_empty() || module.strip_prefix(p).is_some_and(|r| r.is_empty() || r.starts_with('.'))).map(|p| p.1);
    let of = files.iter().map(|f| find(&f.module).ok_or_else(|| format!("{} is in no block", f.module))).collect::<Result<_, _>>()?;
    Ok((names, of))
}

#[derive(Default, Clone)]
struct Sums([u64; 24]);
const COLUMNS: [&str; 24] = [
    "files", "lines", "declarations", "absent", "absent_lines", "free", "free_lines", "files_all_absent", "their_lines", "imports_of_them_elsewhere", "files_all_free", "files_some_absent",
    "unclear", "unclear_lines", "unclear_by_definition", "unclear_instances", "equal_theorems", "equal_lines_same_file", "equal_lines_same_block", "equal_lines_anywhere", "equal_lines_other_visible",
    "equal_to_library", "equal_to_library_lines", "idle_hypotheses",
];

fn add(sums: &mut [Sums], block: usize, column: &str, n: u64) {
    let c = COLUMNS.iter().position(|&x| x == column).expect("a known column");
    sums[block].0[c] += n;
}

pub struct Fact<'a> {
    kind: Kind,
    pub name: &'a str,
    statement: &'a str,
    idle: usize,
}

pub fn fact(line: &str) -> Option<Fact<'_>> {
    let mut c = line.split('\t').skip(1);
    let (kind, name, statement) = (Kind::parse(c.next()?)?, c.next()?, c.next()?);
    let idle = c.nth(4)?;
    Some(Fact { kind, name, statement, idle: if idle.is_empty() { 0 } else { idle.split(',').count() } })
}

/// Lines with code on them, of text without comments.
pub fn code_lines(code: &str) -> usize {
    code.lines().filter(|l| !l.trim().is_empty()).count()
}

/// A constant that Lean or an attribute made, by the look of its name.
fn made(name: &str) -> bool {
    name.starts_with("_private.") || name.split('.').any(|p| p.starts_with('_') || p.starts_with("match_") || p.starts_with("eq_") && p[3..].parse::<u32>().is_ok())
}

/// Who cites whom, from the files that `facts` wrote beside its table, by source declaration.
pub fn cited<'a>(table: &Path, facts: &[Fact<'a>], names: &Names) -> Res<Cited<'a>> {
    let read = |name: &str| std::fs::read(table.with_file_name(name));
    let (cited, ends) = (read("cited")?, read("cited.ends")?);
    let end = |k: usize| ends.get(k * 8..k * 8 + 8).map(|b| u64::from_le_bytes(b.try_into().expect("eight bytes")) as usize).ok_or("cited.ends is of another export");
    let mut of: HashMap<Place, Vec<u32>> = HashMap::new();
    for (c, f) in facts.iter().enumerate() {
        let Some((place, _)) = names.owner(f.name) else { continue };
        let from = if c == 0 { 0 } else { end(2 * c - 1)? };
        of.entry(place).or_default().extend(cited[from * 4..end(2 * c + 1)? * 4].chunks_exact(4).map(|b| u32::from_le_bytes(b.try_into().expect("four bytes"))));
    }
    of.values_mut().for_each(|v| { v.sort_unstable(); v.dedup() });
    Ok(Cited { names: facts.iter().map(|f| f.name).collect(), of })
}

/// `table`: the blocks, one path per line below a heading. Writes into `out` declarations.tsv, unused.tsv and equal.tsv, and a row per block to `per_block`.
pub fn compare(repo: &str, revision: &str, facts: &Path, table: &str, out: &Path, per_block: &Path) -> Res {
    let mut files = sources(repo, revision)?;
    // It states the main definitions and theorems again under the same names, and the export is made without it.
    files.retain(|f| f.path != "Challenge.lean");
    let (names_of_blocks, block) = blocks(&files, table)?;
    let (names, twice) = Names::read(&files);
    let facts_path = facts;
    let text = std::fs::read_to_string(facts)?;
    let facts = text.lines().skip(1).map(|l| fact(l).ok_or_else(|| format!("facts: {l}"))).collect::<Result<Vec<_>, _>>()?;
    let mut direct: HashMap<Place, &Fact> = HashMap::new();
    let mut used: HashSet<Place> = HashSet::new();
    let mut equal: HashMap<&str, (Vec<Place>, Vec<&str>)> = HashMap::new();
    let mut without = String::new();
    for f in &facts {
        let owner = names.owner(f.name);
        if let Some((place, itself)) = owner {
            used.insert(place);
            if itself {
                direct.insert(place, f);
                if f.kind == Kind::Theorem && files[place.0 as usize].items[place.1 as usize].command == Command::Theorem {
                    equal.entry(f.statement).or_default().0.push(place);
                }
            }
        } else {
            writeln!(without, "{}\t{}", f.kind.text(), f.name)?;
            if f.kind == Kind::Theorem && !made(f.name) {
                equal.entry(f.statement).or_default().1.push(f.name);
            }
        }
    }
    names.twins.values().filter(|t| t.iter().any(|p| used.contains(p))).cloned().collect::<Vec<_>>().into_iter().for_each(|t| used.extend(t));
    std::fs::write(out.join("library.tsv"), without)?;
    println!("files {} names given twice {twice} | constants {} of them in the source {} | source declarations used {}, {} of them only through what Lean made", files.len(), facts.len(), direct.len(), used.len(), used.len() - used.iter().filter(|p| direct.contains_key(p)).count());
    let status = files
        .iter()
        .enumerate()
        .map(|(f, file)| {
            let one = |(i, item): (usize, &Item)| match item.command {
                Command::Context | Command::Meta => Status::Unclear("no declaration"),
                _ if used.contains(&(f as u32, i as u32)) => Status::Used,
                _ => unclear(item).map_or(if item.names.is_empty() { Status::Unclear("name not read") } else { Status::Free }, Status::Unclear),
            };
            file.items.iter().enumerate().map(one).collect()
        })
        .collect();
    let cites = cited(facts_path, &facts, &names)?;
    let sees = Sees::new(&files)?;
    let mut tree = Tree { files, status, block, blocks: names_of_blocks };
    tree.follow_text(&sees);
    let mut types: HashSet<&str> = facts.iter().filter(|f| matches!(f.kind, Kind::Inductive | Kind::Def)).map(|f| last_part(f.name)).collect();
    types.extend(tree.files.iter().flat_map(|f| &f.items).filter(|i| matches!(i.command, Command::Other(_))).flat_map(|i| &i.names).map(|n| last_part(n)));
    types.insert("Function"); // `f.foo` for a function
    let mentions = Mentions::read(&tree, &sees, &types, &cites, false, THREADS, &HashSet::new());
    let all = Tests { local: true, known: true, ..Tests::PLAIN };
    let of = |fields, local, known| reasons(&tree, &sees, &mentions, Tests { fields, local, known, ..all });
    let (why, sure, by_local, by_known, by_both) = (of(true, false, false), of(false, false, false), of(true, true, false), of(true, false, true), of(true, true, true));
    let passed_over = mentions.passed_over(&tree, &by_both, all);
    let without = |name: &str, tests: Tests| {
        let old = reasons(&tree, &sees, &mentions, tests);
        let new: Vec<Place> = by_both.iter().filter(|(p, w)| **w != Why::Homonym && old.get(p).is_none_or(|w| *w == Why::Homonym)).map(|x| *x.0).collect();
        let lines: usize = new.iter().map(|p| { let f = &tree.files[p.0 as usize]; let i = &f.items[p.1 as usize]; code_lines(&f.code[i.start..i.end]) }).sum();
        eprintln!("held by the rule `{name}`: {} declarations, {lines} code lines", new.len());
        new
    };
    without("nearest", Tests { nearest: false, ..all });
    without("tactics", Tests { tactics: false, ..all });
    let by_lines = without("lines", Tests { lines: false, ..all });
    eprintln!("{}", mentions.idle_binders(&tree, &by_both, &by_lines.into_iter().collect()));
    // What the list may give up besides `unused`: no text that stays can mean it; and the test that says so.
    let freed = |p: &Place| {
        let tests = [(&why, "unused, same word only"), (&by_local, "unused, local name"), (&by_known, "unused, known word"), (&by_both, "unused, local name and known word")];
        tests.into_iter().find(|t| t.0.get(p) == Some(&Why::Homonym)).map(|t| t.1)
    };
    let mut per_file = String::new();
    let mut sums = vec![Sums::default(); tree.blocks.len()];
    let (mut all, mut unused) = (String::new(), String::new());
    let mut gone: HashMap<&str, usize> = HashMap::new();
    for (f, file) in tree.files.iter().enumerate() {
        let b = tree.block[f];
        add(&mut sums, b, "files", 1);
        add(&mut sums, b, "lines", file.text.lines().count() as u64);
        let (mut declared, mut absent, mut free, mut keeps) = (0, 0, 0, false);
        for (i, item) in file.items.iter().enumerate() {
            let (place, status) = ((f as u32, i as u32), tree.status[f][i]);
            if matches!(item.command, Command::Context | Command::Meta) {
                keeps |= item.command == Command::Meta;
                continue;
            }
            declared += 1;
            let lines = tree.lines(place);
            let mut put = |column: &str, n: u64| add(&mut sums, b, column, n);
            put("declarations", 1);
            let label = match status {
                Status::Used => "used".to_string(),
                Status::Named | Status::Free => {
                    absent += 1;
                    put("absent", 1);
                    put("absent_lines", lines);
                    let status = if by_both.get(&place).is_some_and(|w| *w != Why::Homonym) { Status::Named } else { status };
                    if status == Status::Free {
                        free += 1;
                        put("free", 1);
                        put("free_lines", lines);
                    }
                    if status == Status::Free { "unused".into() } else { freed(&place).unwrap_or("unused, named in text").to_string() }
                }
                Status::Unclear(why) => {
                    keeps = true;
                    put("unclear", 1);
                    put("unclear_lines", lines);
                    match why {
                        "by definition" => put("unclear_by_definition", 1),
                        "instance" | "instance without name" => put("unclear_instances", 1),
                        _ => {}
                    }
                    format!("unclear: {why}")
                }
            };
            let fact = direct.get(&place);
            put("idle_hypotheses", fact.map_or(0, |f| f.idle as u64));
            let kind = match item.command {
                Command::Theorem => "theorem",
                Command::Instance => "instance",
                Command::Example => "example",
                Command::Other(k) => k,
                Command::Context | Command::Meta => "",
            };
            let row = format!("{}\t{}\t{}\t{}\t{kind}\t{}\t{label}", tree.blocks[b], file.path, item.first_line, item.last_line, item.names.join(" "));
            let code = code_lines(&file.code[item.start..item.end]);
            writeln!(all, "{row}\t{}\t{code}\t{}\t{}\t{}\t{}", fact.map_or("", |f| f.statement), why.get(&place).map_or("", |w| w.text()), sure.get(&place).map_or("", |w| w.text()), passed_over.get(&place).map_or("", |s| s), item.attributes.join(", ").replace(['\t', '\n'], " "))?;
            if status != Status::Used {
                writeln!(unused, "{row}")?;
            }
        }
        writeln!(per_file, "{}\t{}\t{}\t{declared}\t{absent}\t{free}\t{}", tree.blocks[b], file.path, code_lines(&file.code), u8::from(keeps))?;
        if declared > 0 && declared == absent && !keeps {
            add(&mut sums, b, "files_all_absent", 1);
            add(&mut sums, b, "their_lines", file.text.lines().count() as u64);
            add(&mut sums, b, "files_all_free", u64::from(free == declared));
            gone.insert(&file.module, b);
        } else {
            add(&mut sums, b, "files_some_absent", u64::from(absent > 0));
        }
    }
    for file in tree.files.iter().filter(|f| !gone.contains_key(f.module.as_str())) {
        file.imports.iter().filter_map(|m| gone.get(m.as_str())).for_each(|&b| add(&mut sums, b, "imports_of_them_elsewhere", 1));
    }
    std::fs::write(out.join("declarations.tsv"), all)?;
    std::fs::write(out.join("unused.tsv"), unused)?;
    std::fs::write(out.join("files.tsv"), per_file)?;
    std::fs::write(out.join("equal.tsv"), equal_statements(&tree, &sees, equal, &mut sums)?)?;
    write_table(&tree, &sums, per_block)
}

/// Lines that go if one member of each group stays, the longest one, so that the number is not too high.
fn equal_statements(tree: &Tree, sees: &Sees, equal: HashMap<&str, (Vec<Place>, Vec<&str>)>, sums: &mut [Sums]) -> Res<String> {
    let mut rows = vec![];
    let rest = |places: &[Place]| places.iter().map(|&p| tree.lines(p)).sum::<u64>() - places.iter().map(|&p| tree.lines(p)).max().unwrap_or(0);
    for (statement, (mut places, library)) in equal {
        places.sort_unstable();
        if places.is_empty() || places.len() + library.len() < 2 {
            continue;
        }
        let block = |p: &Place| tree.block[p.0 as usize];
        let (mut by_file, mut by_block): (BTreeMap<u32, Vec<Place>>, BTreeMap<usize, Vec<Place>>) = Default::default();
        for &p in &places {
            by_file.entry(p.0).or_default().push(p);
            by_block.entry(block(&p)).or_default().push(p);
        }
        by_file.values().for_each(|v| add(sums, block(&v[0]), "equal_lines_same_file", rest(v)));
        by_block.iter().for_each(|(&b, v)| add(sums, b, "equal_lines_same_block", rest(v)));
        let kept = places.iter().copied().max_by_key(|&p| (tree.lines(p), std::cmp::Reverse(p))).ok_or("an empty group")?;
        for &p in places.iter().filter(|&&p| p != kept) {
            add(sums, block(&p), "equal_theorems", 1);
            add(sums, block(&p), "equal_lines_anywhere", tree.lines(p));
            if places.iter().any(|&q| q != p && (q.0 == p.0 || sees.has(p.0, q.0))) {
                add(sums, block(&p), "equal_lines_other_visible", tree.lines(p));
            }
        }
        if !library.is_empty() {
            places.iter().for_each(|p| {
                add(sums, block(p), "equal_to_library", 1);
                add(sums, block(p), "equal_to_library_lines", tree.lines(*p));
            });
        }
        let member = |&(f, i): &Place| {
            let (file, item) = (&tree.files[f as usize], &tree.files[f as usize].items[i as usize]);
            format!("{}:{}:{}", file.module, item.first_line, item.names.join(","))
        };
        let members: Vec<String> = places.iter().map(member).collect();
        rows.push((rest(&places), format!("{}\t{}\t{statement}\t{}\t{}", rest(&places), places.len(), library.join(" | "), members.join(" | "))));
    }
    rows.sort_unstable_by(|a, b| b.cmp(a));
    Ok(rows.into_iter().map(|r| r.1 + "\n").collect())
}

fn write_table(tree: &Tree, sums: &[Sums], path: &Path) -> Res {
    let mut out = format!("block\t{}\n", COLUMNS.join("\t"));
    let mut row = |name: &str, s: &Sums| writeln!(out, "{name}\t{}", s.0.map(|n| n.to_string()).join("\t"));
    let mut total = Sums::default();
    let mut folders: BTreeMap<&str, Sums> = BTreeMap::new();
    for (name, s) in tree.blocks.iter().zip(sums) {
        let folder = folders.entry(name.split('.').next().unwrap_or("")).or_default();
        for i in 0..COLUMNS.len() {
            total.0[i] += s.0[i];
            folder.0[i] += s.0[i];
        }
    }
    row("(all)", &total)?;
    for (name, s) in &folders {
        row(&format!("(folder) {name}"), s)?;
    }
    for (name, s) in tree.blocks.iter().zip(sums) {
        row(name, s)?;
    }
    std::fs::write(path, out)?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Files `A`, `B`, ..: each sees those before it. A declaration whose name ends in `foo` is not in the export, every other one is, and cites `cites`.
    fn why(texts: &[&str], cites: &[&str]) -> Vec<(String, &'static str)> {
        why_by(Tests::PLAIN, texts, cites)
    }

    fn why_by(plain: Tests, texts: &[&str], cites: &[&str]) -> Vec<(String, &'static str)> {
        let names = ["A", "B", "C"];
        let import = |k: usize| names[..k].iter().map(|n| format!("import {n}\n")).collect::<String>();
        let files: Vec<SourceFile> = texts.iter().enumerate().map(|(k, t)| source::read(&format!("{}.lean", names[k]), import(k) + t)).collect();
        let absent = |i: &Item| i.names.iter().any(|n| last_part(n) == "foo");
        let status = files.iter().map(|f| f.items.iter().map(|i| match i.command {
            Command::Context | Command::Meta => Status::Unclear("no declaration"),
            _ if absent(i) => unclear(i).map_or(Status::Free, Status::Unclear),
            _ => Status::Used,
        }).collect()).collect();
        let sees = Sees::new(&files).unwrap();
        let mut tree = Tree { files, status, block: vec![], blocks: vec![] };
        tree.follow_text(&sees);
        let of = tree.files.iter().enumerate().flat_map(|(f, x)| (0..x.items.len()).map(move |i| ((f as u32, i as u32), (0..cites.len() as u32).collect()))).collect();
        let types = HashSet::from(["S", "P", "Short", "Function"]);
        let mentions = Mentions::read(&tree, &sees, &types, &Cited { names: cites.to_vec(), of }, false, 1, &HashSet::new());
        let of = |local, known| reasons(&tree, &sees, &mentions, Tests { local, known, ..plain });
        let runs = [("other", of(false, false)), ("local", of(true, false)), ("known", of(false, true)), ("both", of(true, true))];
        let mut out = vec![];
        for (f, file) in tree.files.iter().enumerate() {
            for (i, item) in file.items.iter().enumerate().filter(|(_, i)| absent(i)) {
                let p = (f as u32, i as u32);
                let says = match tree.status[f][i] {
                    Status::Free if runs[3].1.get(&p).is_none_or(|w| *w == Why::Homonym) => "unused",
                    Status::Free => "held",
                    Status::Named => runs.iter().find(|r| r.1.get(&p) == Some(&Why::Homonym)).map_or("held", |r| r.0),
                    _ => "unclear",
                };
                out.push((item.names.join(" "), says));
            }
        }
        out
    }

    #[test]
    fn what_a_word_can_mean() {
        let foo = "namespace S\ntheorem foo : p := h\nend S\n";
        let top = "theorem foo : p := h\n";
        for (def, user, cites, want) in [
            // It means the declaration, so it is held.
            (foo, "theorem t (x : S) : q := x.foo", &[][..], "held"),
            (foo, "abbrev Short := S\ntheorem t (x : Short) : q := x.foo", &[], "held"),
            (foo, "structure T extends S where\n  a : N\ntheorem t (x : T) : q := x.foo", &[], "held"),
            (foo, "theorem t (S : T) : q := S.foo", &[], "held"),
            (foo, "theorem t : q := .foo", &[], "held"),
            (foo, "open S in\ntheorem t : q := foo", &[], "held"),
            (foo, "open S\ntheorem t : q := by simp [foo]", &[], "held"),
            (foo, "export S (foo)\ntheorem t : q := h", &[], "held"),
            (foo, "namespace S.U\ntheorem t : q := foo\nend S.U", &[], "held"),
            (foo, "alias t := S.foo", &[], "held"),
            (foo, "attribute [simp] S.foo\ntheorem t : q := h", &[], "held"),
            (foo, "macro \"m\" : tactic => `(tactic| exact S.foo)", &[], "held"),
            (foo, "notation \"n\" => S.foo", &[], "held"),
            ("theorem Function.foo : p := h\n", "theorem t (g : A → B) : q := g.foo", &[], "held"),
            (top, "theorem t (foo : p) : q := _root_.foo", &[], "held"),
            (top, "section\nvariable (foo : p)\nend\ntheorem t : q := foo", &[], "held"),
            (top, "theorem t : q := by\n  have foo := foo\n  exact foo", &[], "held"),
            // The proof contains another one, but this name cannot mean that one here.
            (top, "theorem t : q := foo", &["X.foo"], "held"),
            (foo, "theorem t : q := S.foo", &["X.foo"], "held"),
            // It works without being named.
            ("@[instance] theorem foo : p := h\n", "theorem t : q := h", &[], "unclear"),
            ("instance foo : S := h\n", "theorem t : q := h", &[], "unclear"),
            // Something else is meant.
            (foo, "theorem t : q := foo", &[], "other"),
            (foo, "theorem t (x : X) : q := x.foo", &["X.foo"], "known"),
            (top, "open X\ntheorem t : q := foo", &["X.foo"], "known"),
            (top, "theorem t (foo : p) : q := foo", &[], "local"),
            (top, "variable (foo : p)\ntheorem t : q foo := foo", &[], "local"),
            (top, "variable (foo : p)\ndef t : q := foo", &[], "local"),
            (top, "variable (foo : p)\ntheorem t : q := foo", &[], "held"),
            (foo, "open S\ntheorem t (foo : p) (x : X) : q := h foo x.foo", &["X.foo"], "both"),
            (top, "/-- foo -/\ntheorem t : q := h \"foo\" -- foo", &[], "unused"),
        ] {
            let got = why(&[def, user], cites);
            assert_eq!(got[0].1, want, "{user}");
        }
    }

    #[test]
    fn what_is_held_holds() {
        // `foo` in B is held by name and names the first one, although its own `S.foo` would be let go.
        let got = why(&["namespace S\ntheorem foo : p := h\nend S\n", "theorem U.foo : p := S.foo\n", "theorem t : q := U.foo\n"], &[]);
        assert_eq!(got.iter().map(|g| g.1).collect::<Vec<_>>(), ["held", "held"]);
        let got = why(&["namespace S\ntheorem foo : p := h\nend S\n", "theorem U.foo : p := S.foo\n", "theorem t (foo : p) : q := foo\n"], &[]);
        assert_eq!(got.iter().map(|g| g.1).collect::<Vec<_>>(), ["other", "other"]);
    }

    /// Each rule with its case: without it the declaration goes, with it it is held; and where it must not hold.
    #[test]
    fn what_leaves_no_trace_holds() {
        let foo = "namespace S\ntheorem foo : p := h\nend S\n";
        let gone = "theorem U.foo : q := h"; // nothing stays in this file
        let (lines, nearest, tactics) = (Tests { lines: false, ..Tests::PLAIN }, Tests { nearest: false, ..Tests::PLAIN }, Tests { tactics: false, ..Tests::PLAIN });
        let mut cases = vec![];
        for line in [
            "variable (h : IsCompl (cS J) (S.foo Λ p))", "open S\nvariable (p : Ideal Pol) {J : F}\n  (h : IsCompl (cS J) (foo Λ p))", "open S (foo)", "attribute [local simp] S.foo", "export S (foo)",
            "namespace S\nvariable [Fact foo]\nend S", "open S\nvariable (h : foo)\ninclude h",
        ] {
            cases.push((lines, format!("{line}\n{gone}"), vec![], "held"));
        }
        for line in ["variable (h : foo)", "variable (foo : p) (h : foo)", "/-- S.foo -/", "-- open S (foo)", "open S"] {
            cases.push((lines, format!("{line}\n{gone}"), vec![], "other"));
        }
        cases.push((nearest, "open X\nnamespace S\ntheorem t : q := by simp [foo]\nend S".into(), vec!["X.foo"], "held"));
        cases.push((nearest, "namespace X.S\nopen S\ntheorem t : q := foo\nend X.S".into(), vec!["X.S.foo"], "known"));
        cases.push((nearest, "open X S\ntheorem t : q := foo".into(), vec!["X.foo"], "known"));
        for (rule, user, cites, want) in cases {
            let before = why_by(rule, &[foo, &user], &cites)[0].1;
            assert_eq!(before == "held", false, "before: {user}");
            assert_eq!(why(&[foo, &user], &cites)[0].1 == "held", want == "held", "{user}");
        }
        // `held.foo` is not in the export, but `t` writes its name; so nothing shows what `fun_prop` found there.
        for (attribute, tactic, want) in [("fun_prop", "fun_prop", "held"), ("local fun_prop", "simp; fun_prop", "held"), ("gcongr", "gcongr", "held"), ("aesop safe", "aesop", "held"), ("grind =", "grind", "held"),
            ("continuity", "continuity", "held"), ("fun_prop", "gcongr", "unused"), ("simp", "fun_prop", "unused"),
            ("simp", "simp", "held"), ("simp", "simpa [h] using g", "held"), ("local simp", "norm_num", "held"), ("simp", "simp only [h]", "unused"), ("simp", "simp only [h]; simp", "held"),
            ("norm_cast", "exact_mod_cast h", "held"), ("norm_cast", "simp only [h]", "unused")] {
            let texts = [format!("@[{attribute}] theorem a.foo : p := h"), format!("theorem held.b.foo : q := by {tactic}"), "theorem t : q := held.b.foo".into()];
            let texts: Vec<&str> = texts.iter().map(String::as_str).collect();
            assert!(why_by(tactics, &texts, &[])[0].1 != "held", "before: {attribute}");
            assert_eq!(why(&texts, &[])[0].1 == "held", want == "held", "{attribute} {tactic}");
        }
        // A used proof is in the export: what the tactic found there is seen.
        assert_eq!(why(&["@[fun_prop] theorem foo : p := h", "theorem t : q := by fun_prop"], &[])[0].1, "unused");
    }

    #[test]
    fn strings_belong_to_the_command() {
        let foo = "namespace S\ntheorem foo : p := h\nend S\n";
        assert_eq!(why(&[foo, "p2m_open \"R S\"\ntheorem t : q := by simp [foo]"], &[])[0].1, "held");
        assert_eq!(why(&[foo, "p2m_export \"S\" \"foo bar\"\ntheorem t : q := h"], &[])[0].1, "unused");
    }
}
