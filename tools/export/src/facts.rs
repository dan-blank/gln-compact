//! What each constant of a packed export says and uses: hashes, sizes, the constants cited, the hypotheses nothing mentions.
//!
//! The hash of a term does not see numbering, binder names or binder kinds. It does see universe parameters: they are numbered in the
//! order in which the statement mentions them first, so names do not count but which place has which parameter does. Levels are compared
//! as written (`max u v` is not `max v u`).
use crate::Res;
use crate::line::Kind;
use crate::pack::{LevelRow, Pack, Term};
use std::collections::HashMap;
use std::fmt::Write as _;
use std::hash::{BuildHasherDefault, Hasher};
use std::io::Write as _;
use std::path::Path;
use std::sync::atomic::{AtomicU32, Ordering};
use std::sync::mpsc::sync_channel;

const BLOCK: u32 = 256;

fn mix(a: u64, b: u64) -> u64 {
    let wide = u128::from(a ^ 0x9e37_79b9_7f4a_7c15) * u128::from(b ^ 0xe703_7ed1_a0b4_28db);
    (wide as u64) ^ (wide >> 64) as u64
}

pub fn hash(parts: &[u64]) -> u64 {
    parts.iter().fold(0x2d35_8dcc_aa6c_78a5, |h, &p| mix(h.rotate_left(23) ^ p, h ^ 0x8bb8_4b93_962e_acc9))
}

#[derive(Default)]
pub struct Quick(u64);
impl Hasher for Quick {
    fn finish(&self) -> u64 {
        self.0
    }
    fn write(&mut self, bytes: &[u8]) {
        bytes.iter().for_each(|&b| self.0 = mix(self.0, b.into()));
    }
    fn write_u32(&mut self, n: u32) {
        self.0 = mix(n.into(), 0xa076_1d64_78bd_642f);
    }
}
pub type Map<V> = HashMap<u32, V, BuildHasherDefault<Quick>>;

/// Which of the surrounding binders a term mentions: bit `i` for variable `i`; the last bit stands for all further ones and stays.
#[derive(Clone, Copy)]
pub struct Free(u128);
const FAR: u128 = 1 << 127;

impl Free {
    fn under_binder(self) -> Free {
        Free(self.0 >> 1 | self.0 & FAR)
    }
    fn or(self, other: Free) -> Free {
        Free(self.0 | other.0)
    }
    fn has_innermost(self) -> bool {
        self.0 & (1 | FAR) != 0
    }
}

/// What a walk takes for one: `facts` nothing, `equal` the constants that are the same.
#[derive(Default)]
pub struct Same {
    /// Constant -> the first one that is the same; `NONE`: not known yet. Empty: each is itself.
    pub first: Vec<u32>,
    /// Where the statement mentions the universe parameters in another order than `foo.{u, v}` takes them: their places, in the order of the statement.
    pub turned: Map<Vec<u32>>,
}
pub const NONE: u32 = u32::MAX;

pub struct Walk<'a> {
    pack: &'a Pack,
    by_name: &'a Map<u32>,
    same: &'a Same,
    /// The constants of the inductive type in work: they name each other by their place in it.
    pub own: std::ops::Range<u32>,
    seen: Map<(u64, Free)>,
    levels: Map<u64>,
    pub params: Vec<u32>,
    cited: Vec<u32>,
    stack: Vec<(u32, bool)>,
    strings: Map<u64>,
}

impl<'a> Walk<'a> {
    pub fn new(pack: &'a Pack, by_name: &'a Map<u32>, same: &'a Same) -> Walk<'a> {
        Walk { pack, by_name, same, own: 0..0, seen: Map::default(), levels: Map::default(), params: vec![], cited: vec![], stack: vec![], strings: Map::default() }
    }

    /// Forgets the last constant.
    pub fn clear(&mut self) {
        self.seen.clear();
        self.levels.clear();
        self.params.clear();
        self.cited.clear();
        if self.seen.capacity() > 1 << 16 {
            self.seen = Map::default();
        }
    }

    fn level(&mut self, id: u32) -> u64 {
        if let Some(&h) = self.levels.get(&id) {
            return h;
        }
        let h = match self.pack.level(id) {
            LevelRow::Zero => 1,
            LevelRow::Succ(a) => hash(&[2, self.level(a)]),
            LevelRow::Max(a, b) => hash(&[3, self.level(a), self.level(b)]),
            LevelRow::Imax(a, b) => hash(&[4, self.level(a), self.level(b)]),
            LevelRow::Param(name) => {
                let place = self.params.iter().position(|&p| p == name).unwrap_or_else(|| {
                    self.params.push(name);
                    self.params.len() - 1
                });
                hash(&[5, place as u64])
            }
        };
        self.levels.insert(id, h);
        h
    }

    fn string(&mut self, id: u32) -> u64 {
        let bytes = self.pack.string(id);
        *self.strings.entry(id).or_insert_with(|| hash(&bytes.chunks(7).map(|c| c.iter().fold(c.len() as u64, |n, &b| n << 8 | u64::from(b))).collect::<Vec<_>>()))
    }

    /// The constant called `name`, cited here, and as a number that is the same wherever it is cited.
    fn cite(&mut self, name: u32) -> Result<(u32, u64), String> {
        let &decl = self.by_name.get(&name).ok_or_else(|| format!("{} is cited but not in the export", self.pack.name(name)))?;
        self.cited.push(decl);
        if self.own.contains(&decl) {
            return Ok((decl, 1 << 40 | u64::from(decl - self.own.start)));
        }
        match self.same.first.get(decl as usize) {
            Some(&NONE) => Err(format!("{} is cited before it has a number", self.pack.name(name))),
            Some(&first) => Ok((decl, first.into())),
            None => Ok((decl, decl.into())),
        }
    }

    pub fn term(&mut self, root: u32) -> Result<(u64, Free), String> {
        self.stack.push((root, false));
        while let Some((id, ready)) = self.stack.pop() {
            if self.seen.contains_key(&id) {
                continue;
            }
            let term = self.pack.term(id);
            if !ready {
                self.stack.push((id, true));
                match term {
                    Term::App(a, b) | Term::Lam(a, b) | Term::Pi(a, b) => self.stack.extend([(b, false), (a, false)]),
                    Term::Let(a, b, c) => self.stack.extend([(c, false), (b, false), (a, false)]),
                    Term::Proj(_, _, a) => self.stack.push((a, false)),
                    _ => {}
                }
                continue;
            }
            let none = Free(0);
            let got = match term {
                Term::App(f, a) => {
                    let (f, a) = (self.seen[&f], self.seen[&a]);
                    (hash(&[1, f.0, a.0]), f.1.or(a.1))
                }
                Term::Lam(t, b) | Term::Pi(t, b) => {
                    let (t, b) = (self.seen[&t], self.seen[&b]);
                    (hash(&[if matches!(term, Term::Lam(..)) { 2 } else { 3 }, t.0, b.0]), t.1.or(b.1.under_binder()))
                }
                Term::Let(t, v, b) => {
                    let (t, v, b) = (self.seen[&t], self.seen[&v], self.seen[&b]);
                    (hash(&[4, t.0, v.0, b.0]), t.1.or(v.1).or(b.1.under_binder()))
                }
                Term::Var(i) => (hash(&[5, i.into()]), Free(1 << i.min(127))),
                Term::Sort(l) => (hash(&[6, self.level(l)]), none),
                Term::Const(name, start, len) => {
                    let (decl, number) = self.cite(name)?;
                    let (mut parts, levels) = (vec![7, number], self.pack.list(start, len));
                    match self.same.turned.get(&decl) {
                        Some(places) => parts.extend(places.iter().map(|&p| self.level(levels[p as usize]))),
                        None => parts.extend(levels.iter().map(|&l| self.level(l))),
                    }
                    (hash(&parts), none)
                }
                Term::Proj(name, index, of) => {
                    let of = self.seen[&of];
                    (hash(&[8, self.cite(name)?.1, index.into(), of.0]), of.1)
                }
                Term::Nat(s) => (hash(&[9, self.string(s)]), none),
                Term::Str(s) => (hash(&[10, self.string(s)]), none),
            };
            self.seen.insert(id, got);
        }
        Ok(self.seen[&root])
    }

    /// The hypotheses, counted from 0, that neither what follows in the statement nor the proof mentions.
    fn idle(&self, mut ty: u32, value: u32) -> Vec<u32> {
        let (mut out, mut proof) = (vec![], Some(value));
        for i in 0.. {
            let Term::Pi(_, body) = self.pack.term(ty) else { break };
            // A proof with fewer arguments than its statement passes the others on.
            let Some(Term::Lam(_, inner)) = proof.map(|p| self.pack.term(p)) else { break };
            if !self.seen[&body].1.has_innermost() && !self.seen[&inner].1.has_innermost() {
                out.push(i);
            }
            (ty, proof) = (body, Some(inner));
        }
        out
    }

    fn sorted(&mut self) -> Vec<u32> {
        self.cited.sort_unstable();
        self.cited.dedup();
        std::mem::take(&mut self.cited)
    }

    fn decl(&mut self, i: u32, row: &mut String) -> Result<[Vec<u32>; 2], String> {
        let d = self.pack.decl(i);
        self.seen.clear();
        self.levels.clear();
        self.params.clear();
        if self.seen.capacity() > 1 << 22 {
            self.seen = Map::default();
        }
        let statement = self.term(d.ty)?.0;
        let size = self.seen.len();
        let mut by_statement = self.sorted();
        by_statement.retain(|&c| c != i);
        let mut values = vec![];
        for &v in d.values {
            values.push(self.term(v)?.0);
        }
        let mut by_value = self.sorted();
        by_value.retain(|&c| c != i && by_statement.binary_search(&c).is_err());
        let value = match values[..] {
            [] => 0,
            [v] => v,
            _ => hash(&values),
        };
        let idle = if d.kind == Kind::Theorem { self.idle(d.ty, d.values[0]) } else { vec![] };
        let idle: Vec<String> = idle.iter().map(u32::to_string).collect();
        let (kind, name, more) = (d.kind.text(), self.pack.name(d.name), self.seen.len() - size);
        writeln!(row, "{i}\t{kind}\t{name}\t{statement:016x}\t{value:016x}\t{size}\t{more}\t{}\t{}", d.group, idle.join(",")).map_err(|e| e.to_string())?;
        Ok([by_statement, by_value])
    }
}

/// Name -> number of the constant.
pub fn numbers(pack: &Pack) -> Res<Map<u32>> {
    let mut by_name = Map::default();
    for i in 0..pack.decls() {
        if by_name.insert(pack.decl(i).name, i).is_some() {
            return Err(format!("{} is in the export twice", pack.name(pack.decl(i).name)).into());
        }
    }
    Ok(by_name)
}

type Done = Result<(String, Vec<[Vec<u32>; 2]>), String>;

/// Writes `facts.tsv`, a line per constant, and the graph: `cited` holds the numbers of the constants cited one after the other, `cited.ends` for each
/// constant where those of its statement end and where the further ones of its value end (`u64`).
pub fn facts(pack: &Path, out: &Path, threads: u32) -> Res {
    let pack = &Pack::open(pack)?;
    let by_name = numbers(pack)?;
    println!("constants {} names {}", pack.decls(), pack.names());
    let mut tsv = std::io::BufWriter::new(std::fs::File::create(out.join("facts.tsv.part"))?);
    writeln!(tsv, "id\tkind\tname\tstatement\tvalue\tterms_statement\tterms_value\tcame_with\tidle_hypotheses")?;
    let mut cited = std::io::BufWriter::new(std::fs::File::create(out.join("cited"))?);
    let mut ends = std::io::BufWriter::new(std::fs::File::create(out.join("cited.ends"))?);
    let (counter, by_name, same) = (&AtomicU32::new(0), &by_name, &Same::default());
    std::thread::scope(|scope| -> Res {
        let (send, receive) = sync_channel::<(u32, Done)>(64);
        for _ in 0..threads {
            let send = send.clone();
            scope.spawn(move || {
                let mut walk = Walk::new(pack, by_name, same);
                loop {
                    let first = counter.fetch_add(BLOCK, Ordering::Relaxed);
                    if first >= pack.decls() {
                        return;
                    }
                    let mut text = String::new();
                    let graph = (first..(first + BLOCK).min(pack.decls())).map(|i| walk.decl(i, &mut text)).collect::<Result<_, _>>();
                    if send.send((first, graph.map(|g| (text, g)))).is_err() {
                        return;
                    }
                }
            });
        }
        drop(send);
        let (mut waiting, mut next, mut total) = (HashMap::new(), 0, 0u64);
        for (first, done) in receive {
            waiting.insert(first, done?);
            while let Some((text, graph)) = waiting.remove(&next) {
                tsv.write_all(text.as_bytes())?;
                for lists in &graph {
                    for list in lists {
                        total += list.len() as u64;
                        cited.write_all(bytemuck::cast_slice(list))?;
                        ends.write_all(&total.to_le_bytes())?;
                    }
                }
                next += BLOCK;
            }
        }
        println!("cited {total}");
        Ok(())
    })?;
    for mut w in [tsv, cited, ends] {
        w.flush()?;
    }
    std::fs::rename(out.join("facts.tsv.part"), out.join("facts.tsv"))?;
    Ok(())
}
