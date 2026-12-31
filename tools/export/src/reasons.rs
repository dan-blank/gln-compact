//! Why text that stays holds on to declarations the proof does not contain. `compare` only asks whether the last name part stands anywhere; here a
//! written name must be able to mean the declaration: by the namespaces around it and opened in the file, or as `x.foo`.
use crate::bound::{Bound, arguments, bound};
use crate::compare::{Place, Sees, Status, Tree, last_part};
use crate::source::{Command, Item, SourceFile, in_word};
use std::collections::{HashMap, HashSet};

/// The first that holds, in this order.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Why {
    /// A used or undecidable declaration writes its name.
    Name,
    /// Such a declaration has `.foo`, which may or may not be this one.
    Field,
    /// Lists: `open X (a)`, `attribute`, `export`, `p2m_export`.
    List,
    /// `notation`, `macro` and the like.
    Notation,
    /// It has an attribute that a tactic looks for, and a declaration that is held without being in the export uses that tactic.
    Tactic,
    /// Only declarations that are held themselves.
    Chain,
    /// No written name can mean it: the same word stands for something else.
    Homonym,
}

impl Why {
    pub fn text(self) -> &'static str {
        match self {
            Why::Name => "named by what stays",
            Why::Field => "perhaps meant by `.name` in what stays",
            Why::List => "in a list (open, attribute, export)",
            Why::Notation => "in a notation or macro",
            Why::Tactic => "by its attribute, for a tactic in what is held",
            Why::Chain => "only by held ones",
            Why::Homonym => "same word only",
        }
    }
}

struct Mention {
    word: u32,
    /// Byte of the file where the written name starts.
    at: usize,
    /// What is written, up to the word.
    path: String,
    /// Something with a dot stands before the word.
    dotted: bool,
    /// Bytes of the word itself.
    bytes: (u32, u32),
    /// A dot or a sign stands right before all that is written.
    behind: bool,
}

fn mentions(file: &SourceFile, item: usize, wanted: &HashMap<&str, u32>) -> Vec<Mention> {
    let i = &file.items[item];
    // What stands between quotation marks behind `p2m_open` are namespaces, and `drop` takes the names of `p2m_export` out itself.
    let code = &file.code[i.start..i.end];
    let inside = |c: char| in_word(c) || matches!(c, '.' | '«' | '»');
    let mut out = vec![];
    let mut before = ' ';
    for written in code.split(|c| !inside(c)).filter(|r| !r.is_empty()) {
        let start = i.start + (written.as_ptr() as usize - code.as_ptr() as usize);
        let run: std::borrow::Cow<str> = if written.contains(['«', '»']) { written.replace(['«', '»'], "").into() } else { written.into() };
        let mut at = 0;
        for part in run.split('.') {
            let end = at + part.len();
            if let Some(&word) = wanted.get(part) {
                out.push(Mention { word, at: start, path: run[..end].trim_start_matches('.').to_string(), dotted: at > 0 || before == '.', behind: before == '.' || run.starts_with('.') || written.len() != run.len() || i.start < start && file.code[..start].ends_with([')', ']', '}', '⟩', '$', '#']), bytes: if written.len() == run.len() { ((start + at) as u32, (start + end) as u32) } else { (0, 0) } });
            }
            at = end + 1;
        }
        before = run.chars().last().unwrap_or(' ');
    }
    out
}

/// Namespaces that a line makes readable in every file: `export`, `p2m_export`, `p2m_alias`.
pub fn everywhere(files: &[SourceFile]) -> HashSet<&str> {
    let mut everywhere: HashSet<&str> = HashSet::new();
    for file in files {
        for i in &file.items {
            let text = file.text[i.start..i.end].trim_start();
            if i.command == Command::Context && (text.starts_with("p2m_export") || text.starts_with("p2m_alias") || text.starts_with("export")) {
                everywhere.extend(text.split(|c: char| c.is_whitespace() || c == '"').filter(|w| !w.is_empty()).nth(1));
            }
        }
    }
    everywhere
}

/// The namespaces a file opens or exports, as written.
pub fn opened(file: &SourceFile) -> HashSet<String> {
    let mut out = HashSet::new();
    for i in file.items.iter().filter(|i| i.command == Command::Context) {
        let text = file.text[i.start..i.end].trim_start();
        if text.starts_with("p2m_") {
            out.extend(text.split('"').skip(1).step_by(2).flat_map(str::split_whitespace).map(str::to_string));
        }
    }
    let mut words = file.code.split(|c: char| c.is_whitespace() || matches!(c, '(' | ')')).filter(|w| !w.is_empty()).peekable();
    while let Some(w) = words.next() {
        if matches!(w, "open" | "export") {
            while let Some(n) = words.next_if(|n| n.starts_with(|c: char| c.is_alphabetic() || c == '«' || c == '_') && !matches!(*n, "in" | "theorem" | "lemma" | "def" | "variable" | "namespace" | "section" | "open")) {
                out.insert(n.trim_start_matches("_root_.").replace(['«', '»'], ""));
            }
        }
    }
    out
}

/// Whether the name or one of its ends behind a dot is in the set.
fn end_in(name: &str, set: &HashSet<String>) -> bool {
    std::iter::successors(Some(name), |n| n.split_once('.').map(|s| s.1)).any(|n| set.contains(n))
}

fn ends_at_dot(name: &str, end: &str) -> bool {
    name.strip_suffix(end).is_some_and(|r| r.is_empty() || r.ends_with('.'))
}

/// What a word in the text may say about a declaration that is not in the export.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Default)]
pub struct Says {
    /// The written name can be its name there.
    named: bool,
    /// The word stands behind a dot, and a term can have the type that the name of the declaration starts with.
    field: bool,
    /// The written name starts with a name bound in this declaration or by `variable`. `x.foo` stays a `field`.
    local: bool,
    /// The proof in the export contains another constant that the written name can mean, or one with this end.
    named_known: bool,
    field_known: bool,
    /// Lean takes this declaration before those other constants: by a namespace further in, or by a namespace and not by `open`.
    nearer: bool,
}

impl Says {
    /// For the dump: named, field, local, named_known, field_known, nearer.
    pub fn bits(self) -> u8 {
        [self.named, self.field, self.local, self.named_known, self.field_known, self.nearer].iter().enumerate().fold(0, |b, (k, x)| b | (*x as u8) << k)
    }
}

pub struct Edge {
    pub to: Place,
    pub at: u32,
    /// Bytes of the word itself, the last part of what is written; empty where «» shift them.
    pub word: (u32, u32),
    pub says: Says,
    /// Bit 1: no other declaration can be meant; 2: a declaration of a nearer namespace is meant; 4: in the heading, before the last `=` of it.
    pub more: u8,
    /// For `x.foo`: the type that must stay for it to mean this; ANY: no such rule; NEVER: there is no such type.
    pub if_type: Place,
}

pub const ANY: Place = (u32::MAX, u32::MAX);
pub const NEVER: Place = (u32::MAX, 0);

/// The bytes of a declaration in which its statement stands; of an equation only what is left of the last sign.
pub fn heading(code: &str) -> (usize, usize) {
    const KEYS: [&str; 11] = ["theorem", "lemma", "def", "abbrev", "instance", "structure", "class", "inductive", "opaque", "irreducible_def", "example"];
    let (mut depth, mut from, mut sign, mut end) = (0i32, None, None, code.len());
    let mut word = 0;
    let mut chars = code.char_indices().peekable();
    while let Some((at, c)) = chars.next() {
        match c { '(' | '[' | '{' | '⟨' | '⦃' => depth += 1, ')' | ']' | '}' | '⟩' | '⦄' => depth -= 1, _ => {} }
        if !in_word(c) { word = at + c.len_utf8(); }
        let last = in_word(c) && !chars.peek().is_some_and(|n| in_word(n.1));
        if from.is_none() {
            if last && depth == 0 && KEYS.contains(&&code[word..at + c.len_utf8()]) { from = Some(at); }
            continue;
        }
        if depth == 0 {
            if code[at..].starts_with(":=") || c == '|' || last && &code[word..at + c.len_utf8()] == "where" { end = at; break; }
            if c == '↔' || c == '=' && !code[..at].ends_with([':', '<', '>', '!', '=']) && !code[at..].starts_with("=>") { sign = Some(at); }
        }
    }
    (from.unwrap_or(code.len()), sign.unwrap_or(end))
}

/// Which mentions count.
#[derive(Clone, Copy)]
pub struct Tests {
    pub fields: bool,
    pub local: bool,
    pub known: bool,
    /// `known` gives way to `nearer`.
    pub nearest: bool,
    /// `variable`, `open` and the like hold what they name even where every declaration of their file is unused: a block may leave some of them.
    pub lines: bool,
    /// `TACTICS`.
    pub tactics: bool,
}

impl Tests {
    /// What today's list asks: every word that can mean the declaration counts.
    pub const PLAIN: Tests = Tests { fields: true, local: false, known: false, nearest: true, lines: true, tactics: true };

    /// Whether it counts, and then whether by name.
    pub fn count(self, s: Says) -> Option<bool> {
        let named = s.named && !(self.local && s.local) && !(self.known && s.named_known && !(self.nearest && s.nearer));
        let field = self.fields && s.field && !(self.known && s.field_known);
        (named || field).then_some(named)
    }
}

/// The constants of the export that a source declaration cites.
pub struct Cited<'a> {
    pub names: Vec<&'a str>,
    pub of: HashMap<Place, Vec<u32>>,
}

pub struct Mentions {
    of: Vec<Vec<Vec<Edge>>>,
    /// The tactics of `TACTICS` that a declaration uses which may be missing in the export, so that no term shows what they found; 0 for others.
    pub uses: Vec<Vec<u16>>,
    /// The declarations that are not in the export and that such a tactic can find.
    pub finds: Vec<(Place, u16)>,
}

/// Attributes, and the tactics that look for them.
const TACTICS: [(&[&str], &[&str]); 9] = [
    (&["fun_prop"], &["fun_prop"]),
    (&["continuity", "measurability", "aesop"], &["continuity", "measurability", "aesop", "aesop_cat", "cat_disch"]),
    (&["gcongr", "mono"], &["gcongr", "mono"]),
    (&["bound"], &["bound"]),
    (&["grind"], &["grind"]),
    (&["ext"], &["ext", "ext1", "aesop", "aesop_cat", "cat_disch"]),
    (&["symm", "refl", "trans"], &["symm", "rfl", "trans", "calc", "gcongr"]),
    (&["simp", "simps"], &["simp", "simpa", "simp_all", "simp_all_arith", "simp_arith", "dsimp", "norm_num", "norm_num1", "field_simp", "aesop", "aesop_cat", "cat_disch"]),
    (&["norm_cast", "push_cast"], &["norm_cast", "push_cast", "exact_mod_cast", "mod_cast", "assumption_mod_cast", "simp", "simpa", "zify", "qify", "rify"]),
];

/// The bits of those rows of `TACTICS` that have one of the words.
fn tactics<'a>(words: impl Iterator<Item = &'a str>, side: impl Fn(&(&'static [&'static str], &'static [&'static str])) -> &'static [&'static str]) -> u16 {
    words.fold(0u16, |bits, w| TACTICS.iter().enumerate().filter(|t| side(t.1).contains(&w)).fold(bits, |b, t| b | 1 << t.0))
}

/// The words of a text, without a tactic that is told what to use: `simp only [..]` looks for no attribute.
fn open_ended(text: &str) -> impl Iterator<Item = &str> {
    let mut words = text.split(|c| !in_word(c)).filter(|w| !w.is_empty()).peekable();
    std::iter::from_fn(move || loop {
        let w = words.next()?;
        if words.peek() != Some(&"only") {
            return Some(w);
        }
    })
}

/// The name without the prefix that private ones have.
fn public(name: &str) -> &str {
    name.strip_prefix("_private.").and_then(|r| r.split_once(".0.")).map_or(name, |r| r.1)
}

/// Counts the sections and namespaces a context command opens (above 0) or closes.
pub fn scopes(code: &str) -> i32 {
    let mut words = code.split_whitespace().skip_while(|w| matches!(*w, "noncomputable" | "public" | "meta"));
    let parts = |w: Option<&str>| w.map_or(1, |n| n.split('.').count() as i32);
    match words.next() {
        Some("section" | "namespace") => parts(words.next()),
        Some("mutual") => 1,
        Some("end") => -parts(words.next()),
        _ => 0,
    }
}

/// Whether a `variable` line makes `name` a local one at this place. In the proof of a theorem only if the statement has the word: Lean adds no other variable.
pub fn held_by_variable(variables: &[Vec<&str>], locals: &Bound, code: &str, at: usize, name: &str) -> bool {
    let stated = || code.match_indices(name).take_while(|m| !locals.proof(m.0)).any(|m| !code[..m.0].ends_with(|c| in_word(c) || c == '.') && !code[m.0 + name.len()..].starts_with(in_word));
    variables.iter().any(|v| v.contains(&name)) && (!locals.proof(at) || stated())
}

fn absent(tree: &Tree, (f, i): Place) -> bool {
    matches!(tree.status[f as usize][i as usize], Status::Named | Status::Free)
}

impl Mentions {
    /// `types`: last parts of names that can stand before a dot because a term has that type. `every`: all places of a word, not only the first.
    pub fn read(tree: &Tree, sees: &Sees, types: &HashSet<&str>, cited: &Cited, every: bool, threads: usize, theirs: &HashSet<&str>) -> Mentions {
        let files = &tree.files;
        let (mut wanted, mut by_word): (HashMap<&str, u32>, Vec<Vec<(Place, &str, bool)>>) = Default::default();
        for (f, file) in files.iter().enumerate() {
            for (i, item) in file.items.iter().enumerate().filter(|&(i, _)| absent(tree, (f as u32, i as u32))) {
                for name in &item.names {
                    let n = *wanted.entry(last_part(name)).or_insert(by_word.len() as u32);
                    if n as usize == by_word.len() {
                        by_word.push(vec![]);
                    }
                    by_word[n as usize].push(((f as u32, i as u32), name, item.private));
                }
            }
        }
        // All declarations with a wanted word, and the full names of all types.
        // With each one whether it is `protected` and whether it is `private`: looking that up in its file is what costs.
        let mut all_by_word: Vec<Vec<(Place, &str, bool, bool)>> = vec![vec![]; by_word.len()];
        let mut type_of: HashMap<&str, Vec<Place>> = HashMap::new();
        for (f, file) in files.iter().enumerate() {
            for (i, item) in file.items.iter().enumerate() {
                let kept = file.code[item.start..item.end].split_whitespace().take(12).any(|w| w == "protected");
                for name in &item.names {
                    if let Some(&w) = wanted.get(last_part(name)) {
                        all_by_word[w as usize].push(((f as u32, i as u32), name, kept, item.private));
                    }
                    if matches!(item.command, Command::Other(_)) {
                        type_of.entry(name).or_default().push((f as u32, i as u32));
                    }
                }
            }
        }
        let our_last: HashSet<&str> = files.iter().flat_map(|f| &f.items).filter(|i| matches!(i.command, Command::Other(_))).flat_map(|i| &i.names).map(|n| last_part(n)).collect();
        let everywhere = everywhere(files);
        let word_of: Vec<Option<u32>> = cited.names.iter().map(|n| wanted.get(last_part(n)).copied()).collect();
        let one = |f: usize| -> Vec<Vec<Edge>> {
            let (file, opens) = (&files[f], opened(&files[f]));
            let mut variables: Vec<Vec<&str>> = vec![vec![]];
            let mut out = Vec::with_capacity(file.items.len());
            // Of all with this last name, those the file sees: asked once per file and word, in the order of the lists.
            type Seen<'a> = (Vec<&'a (Place, &'a str, bool, bool)>, Vec<&'a (Place, &'a str, bool)>);
            let mut near: HashMap<u32, Seen> = HashMap::new();
            // What a written path can mean from other files depends only on the namespaces around it: the nearest and how many, and the wanted ones with rank, field, wide and type.
            type Means = ((usize, usize), Vec<(Place, usize, bool, bool, Place)>);
            let mut means: HashMap<(String, bool), Means> = HashMap::new();
            let mut around_it: (&str, &str) = ("", "");
            let sight = |c: Place, private: bool| c.0 == f as u32 || sees.has(f as u32, c.0) && !private;
            for (i, item) in file.items.iter().enumerate() {
                let (place, code) = ((f as u32, i as u32), &file.code[item.start..item.end]);
                let mut locals = Bound::default();
                match item.command {
                    Command::Context => {
                        let n = scopes(code);
                        variables.extend((0..n).map(|_| vec![]));
                        variables.truncate((variables.len() as i32 + n.min(0)).max(1) as usize);
                        if code.trim_start().starts_with("variable") || code.trim_start().starts_with("universe") {
                            variables.last_mut().expect("the outermost stays").extend(arguments(code));
                            locals = bound(code);
                        }
                    }
                    Command::Meta => {}
                    _ => locals = bound(code),
                }
                let space = item.names.first().and_then(|n| n.rsplit_once('.')).map_or(item.space.as_str(), |n| n.0);
                if around_it != (space, item.space.as_str()) {
                    (around_it, _) = ((space, item.space.as_str()), means.clear());
                }
                // Whether `path` can be written here for `name`: 0 no, 1 by its full name or `open`, more by a namespace around, the most by the innermost.
                let can = |name: &str, path: &str| -> usize {
                    if !ends_at_dot(name, path) {
                        return 0;
                    }
                    let rest = name[..name.len() - path.len()].trim_end_matches('.');
                    let around = |s: &str| s.strip_prefix(rest).is_some_and(|r| r.is_empty() || r.starts_with('.'));
                    if !rest.is_empty() && (around(space) || around(&item.space)) { 1 + rest.len() } else { usize::from(rest.is_empty() || everywhere.contains(rest) || end_in(rest, &opens)) }
                };
                let mut known: HashMap<u32, Vec<&str>> = HashMap::new();
                for &c in cited.of.get(&place).into_iter().flatten() {
                    if let Some(w) = word_of[c as usize] {
                        let name = public(cited.names[c as usize]);
                        if !item.names.iter().any(|n| n == name) {
                            known.entry(w).or_default().push(name);
                        }
                    }
                }
                let head = heading(code);
                let mut seen: HashSet<(Place, Says, u32)> = HashSet::new();
                let mut edges = vec![];
                let meta = item.command == Command::Meta;
                // The name that a declaration gives itself means no other one.
                let own = match item.command {
                    Command::Context | Command::Meta | Command::Example => usize::MAX,
                    _ if item.names.is_empty() || head.0 >= code.len() => usize::MAX,
                    _ => { let after = head.0 + code[head.0..].chars().next().map_or(1, char::len_utf8); after + (code[after..].len() - code[after..].trim_start().len()) }
                };
                for m in mentions(file, i, &wanted) {
                    if m.at - item.start == own { continue }
                    let path = m.path.strip_prefix("_root_.").unwrap_or(&m.path);
                    // `_root_.c` means `c` alone, however near another one is.
                    let rooted = path.len() != m.path.len();
                    let can = |name: &str, path: &str| if rooted { usize::from(name == path) } else { can(name, path) };
                    let first = m.path.split('.').next().unwrap_or("");
                    let local = !meta && (locals.has(first, m.at - item.start) || item.command != Command::Context && held_by_variable(&variables, &locals, code, m.at - item.start, first));
                    let ends = known.get(&m.word);
                    let nearest = ends.into_iter().flatten().map(|n| can(n, path)).max().unwrap_or(0);
                    // The best of all that is declared and seen here: how near, and by how many.
                    let (mut best, mut others) = (0, 0);
                    let (all_near, wanted_near) = near.entry(m.word).or_insert_with(|| (all_by_word[m.word as usize].iter().filter(|c| sight(c.0, c.3)).collect(), by_word[m.word as usize].iter().filter(|c| sight(c.0, c.2)).collect()));
                    let nearness = |kept: bool, name: &str| if kept && !path.contains('.') { 0 } else { can(name, path) };
                    let more = |(best, others): (usize, usize), k: usize| if k > best { (k, 1) } else { (best, others + usize::from(k == best)) };
                    let key = (m.path.clone(), m.dotted);
                    let (elsewhere, meant) = &*means.entry(key).or_insert_with(|| {
                        let meant = wanted_near.iter().filter_map(|&&(to, name, _)| {
                            let (rank, field) = (can(name, path), m.dotted && name.rsplit_once('.').is_some_and(|(t, _)| types.contains(last_part(t))));
                            let rest = name.rsplit_once('.').map_or("", |n| n.0);
                            let wide = name.strip_suffix(path).is_some_and(|r| everywhere.contains(r.trim_end_matches('.'))) || everywhere.contains(rest);
                            let if_type = match type_of.get(rest) {
                                _ if wide || !field => ANY,
                                Some(t) => if t.iter().all(|t| absent(tree, *t)) { t[0] } else { ANY },
                                None if our_last.contains(last_part(rest)) && !theirs.contains(last_part(rest)) => NEVER,
                                None => ANY,
                            };
                            (rank > 0 || field).then_some((to, rank, field, wide, if_type))
                        });
                        (all_near.iter().filter(|c| c.0.0 != f as u32).fold((0, 0), |b, c| more(b, nearness(c.2, c.1))), meant.collect())
                    });
                    if !m.behind && !local {
                        (best, others) = all_near.iter().filter(|c| c.0.0 == f as u32 && c.0.1 < i as u32).fold(*elsewhere, |b, c| more(b, nearness(c.2, c.1)));
                    }
                    for &(to, rank, field, wide, if_type) in meant {
                        if to == place {
                            continue;
                        }
                        let named = rank > 0;
                        let says = Says { named, field, local, named_known: nearest > 0, field_known: ends.is_some(), nearer: rank > nearest };
                        if seen.insert((to, says, if every { m.bytes.0 } else { 0 })) {
                            let sure = !m.behind && !local && rank > 1 && rank == best && others == 1 && !wide;
                            let beaten = !m.behind && !local && best > 1 && best > rank && !wide;
                            let at = m.at - item.start;
                            edges.push(Edge { to, at: m.at as u32, word: m.bytes, says, more: sure as u8 | (beaten as u8) << 1 | ((at >= head.0 && at < head.1) as u8) << 2, if_type });
                        }
                    }
                }
                edges.shrink_to_fit();
                out.push(edges);
            }
            out
        };
        let next = std::sync::atomic::AtomicUsize::new(0);
        let mut of: Vec<(usize, Vec<Vec<Edge>>)> = std::thread::scope(|scope| {
            let work = || std::iter::from_fn(|| Some(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed)).filter(|&f| f < files.len())).map(|f| (f, one(f))).collect::<Vec<_>>();
            let running: Vec<_> = (0..threads).map(|_| scope.spawn(work)).collect();
            running.into_iter().flat_map(|t| t.join().expect("a reading thread does not panic")).collect()
        });
        of.sort_unstable_by_key(|x| x.0);
        let uses = files.iter().zip(&tree.status).map(|(file, status)| {
            let one = |(i, s): (&Item, &Status)| match i.command {
                Command::Context | Command::Meta => 0,
                _ if *s == Status::Used => 0,
                _ => tactics(open_ended(&file.code[i.start..i.end]), |t| t.1),
            };
            file.items.iter().zip(status).map(one).collect()
        });
        let all = files.iter().enumerate().flat_map(|(f, file)| file.items.iter().enumerate().map(move |(i, item)| ((f as u32, i as u32), item)));
        let finds = all.filter(|(p, i)| !i.attributes.is_empty() && absent(tree, *p)).map(|(p, i)| (p, tactics(i.attributes.iter().flat_map(|a| a.split(|c| !in_word(c))), |t| t.0))).filter(|x| x.1 > 0);
        Mentions { uses: uses.collect(), finds: finds.collect(), of: of.into_iter().map(|x| x.1).collect() }
    }

    pub fn edges(&self, p: Place) -> &[Edge] {
        &self.of[p.0 as usize][p.1 as usize]
    }

    /// How many of `held` a `variable` line names in a binder that nothing below it in the file uses, among what stays: a later rule could take the
    /// binder out. Only counted. `[Foo x]` without a name is counted apart: Lean takes it in on its own.
    pub fn idle_binders(&self, tree: &Tree, why: &HashMap<Place, Why>, held: &HashSet<Place>) -> String {
        let goes = |p: Place| absent(tree, p) && why.get(&p).is_none_or(|w| *w == Why::Homonym);
        let mut kinds: HashMap<Place, [bool; 4]> = HashMap::new();
        for (f, file) in tree.files.iter().enumerate() {
            for (i, item) in file.items.iter().enumerate().filter(|(_, i)| i.command == Command::Context) {
                let code = &file.code[item.start..item.end];
                for e in self.edges((f as u32, i as u32)).iter().filter(|e| held.contains(&e.to) && Tests::PLAIN.count(e.says).is_some()) {
                    let (mut depth, mut from) = (0, 0);
                    for (at, c) in code[..e.at as usize - item.start].char_indices() {
                        match c {
                            '(' | '[' | '{' | '⦃' | '⟨' => { if depth == 0 { from = at + c.len_utf8() } depth += 1 }
                            ')' | ']' | '}' | '⦄' | '⟩' => depth -= 1,
                            _ => {}
                        }
                    }
                    let names: Vec<&str> = code[from..].split_once(':').map_or("", |s| s.0).split_whitespace().collect();
                    let used = |k: usize| !goes((f as u32, k as u32)) && file.code[file.items[k].start..file.items[k].end].split(|c| !in_word(c)).any(|w| names.contains(&w));
                    let kind = if !code.starts_with("variable") {
                        0
                    } else if depth == 0 || names.is_empty() || names.iter().any(|n| n.contains(['[', '(', '{', ']'])) {
                        1
                    } else if (i + 1..file.items.len()).any(used) {
                        2
                    } else {
                        3
                    };
                    kinds.entry(e.to).or_default()[kind] = true;
                }
            }
        }
        let n = |k: usize| kinds.values().filter(|v| v[k]).count();
        let idle = kinds.values().filter(|v| **v == [false, false, false, true]).count();
        format!("of these named on a line: {}; `open` and others {}, binder without a name {}, binder used below {}, binder not used {} (nothing else holds them: {idle})", kinds.len(), n(0), n(1), n(2), n(3))
    }

    /// For every declaration that goes under `tests` but not under `PLAIN`: a place in what stays where its name was not counted, and why not.
    pub fn passed_over(&self, tree: &Tree, why: &HashMap<Place, Why>, tests: Tests) -> HashMap<Place, String> {
        let mut out = HashMap::new();
        for (f, file) in tree.files.iter().enumerate() {
            for i in 0..file.items.len() {
                let p = (f as u32, i as u32);
                if absent(tree, p) && why.get(&p).is_none_or(|w| *w == Why::Homonym) {
                    continue;
                }
                for e in self.edges(p).iter().filter(|e| tests.count(e.says).is_none() && Tests::PLAIN.count(e.says).is_some()) {
                    out.entry(e.to).or_insert_with(|| {
                        let line = file.text[..e.at as usize].matches('\n').count() + 1;
                        format!("{} {}:{line}", if e.says.local && e.says.named { "local" } else { "known" }, file.path)
                    });
                }
            }
        }
        out
    }
}

/// Gives the reason for every `Named` declaration. Without `fields`, `x.foo` counts for nothing: what is held then is held for certain.
pub fn reasons(tree: &Tree, sees: &Sees, mentions: &Mentions, tests: Tests) -> HashMap<Place, Why> {
    let files = &tree.files;
    let absent = |p: Place| absent(tree, p);
    let mut why: HashMap<Place, Why> = HashMap::new();
    // Only without `lines`: a file with a notation or macro stays, whatever else it has.
    let mut alive: Vec<bool> = files.iter().map(|f| tests.lines || f.items.iter().all(|i| i.command == Command::Context) || f.items.iter().any(|i| i.command == Command::Meta)).collect();
    let names_of = |p: Place| mentions.edges(p).iter().filter_map(move |e| tests.count(e.says).map(|named| (e.to, named)));
    // First what stays anyway, then the lists and notations of its files, then what these hold.
    let roots = |context: bool| -> Vec<Place> {
        let all = files.iter().enumerate().flat_map(|(f, file)| (0..file.items.len()).map(move |i| (f as u32, i as u32)));
        all.filter(|&(f, i)| !absent((f, i)) && matches!(files[f as usize].items[i as usize].command, Command::Context | Command::Meta) == context).collect()
    };
    let mut stack: Vec<Place> = vec![];
    // What the tactics of `p` can find: once for a file.
    let mut searched = vec![0u16; files.len()];
    let mut found_by = |p: Place| -> Vec<Place> {
        let new = if tests.tactics { mentions.uses[p.0 as usize][p.1 as usize] & !searched[p.0 as usize] } else { 0 };
        searched[p.0 as usize] |= new;
        let all = if new > 0 { &mentions.finds[..] } else { &[] };
        all.iter().filter(|x| x.1 & new > 0 && x.0 != p && (x.0.0 == p.0 || sees.has(p.0, x.0.0) && !files[x.0.0 as usize].items[x.0.1 as usize].private)).map(|x| x.0).collect()
    };
    for p in roots(false) {
        alive[p.0 as usize] = true;
        for q in found_by(p) {
            why.entry(q).or_insert_with(|| { stack.push(q); Why::Tactic });
        }
        for (q, named) in names_of(p) {
            let w = if named { Why::Name } else { Why::Field };
            let old = why.entry(q).or_insert_with(|| { stack.push(q); w });
            *old = w.min(*old);
        }
    }
    for &(f, _) in &stack {
        alive[f as usize] = true;
    }
    let mut contexts = roots(true);
    loop {
        let (now, later): (Vec<Place>, Vec<Place>) = contexts.into_iter().partition(|p| alive[p.0 as usize]);
        contexts = later;
        for p in now {
            let w = if files[p.0 as usize].items[p.1 as usize].command == Command::Meta { Why::Notation } else { Why::List };
            for (q, named) in names_of(p) {
                // A `variable` or `include` line writes types, not lists; `x.foo` there is as weak as elsewhere.
                why.entry(q).or_insert_with(|| { stack.push(q); if named { w } else { Why::Field } });
            }
        }
        if stack.is_empty() {
            break;
        }
        while let Some(p) = stack.pop() {
            alive[p.0 as usize] = true;
            for q in found_by(p) {
                why.entry(q).or_insert_with(|| { stack.push(q); Why::Tactic });
            }
            for (q, _) in names_of(p) {
                why.entry(q).or_insert_with(|| { stack.push(q); Why::Chain });
            }
        }
    }
    for (f, file) in files.iter().enumerate() {
        for i in 0..file.items.len() {
            if tree.status[f][i] == Status::Named {
                why.entry((f as u32, i as u32)).or_insert(Why::Homonym);
            }
        }
    }
    why
}
