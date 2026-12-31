//! The export as flat tables on disk, eight bytes for a frequent term, so that later passes need neither the 100 GB text nor the memory
//! to hold it. A table is a file of rows of `u32`; rows are numbered as in the export.
use crate::line::{Decl, Expr, Kind, Level, Line, Part};
use crate::{Res, stream};
use bytemuck::cast_slice;
use memmap2::Mmap;
use std::collections::HashMap;
use std::fs::File;
use std::io::{BufWriter, Write};
use std::path::Path;

/// Set in one or both numbers of a row of `terms`: what the row is. Terms are numbered below this.
const MARK: u32 = 1 << 31;
/// The name before the empty one.
const NONE: u32 = u32::MAX;

#[derive(Clone, Copy)]
pub enum Term {
    App(u32, u32),
    /// Type and body.
    Lam(u32, u32),
    Pi(u32, u32),
    Let(u32, u32, u32),
    Var(u32),
    Sort(u32),
    /// Name, and where its levels are in `lists`.
    Const(u32, u32, u32),
    Proj(u32, u32, u32),
    Nat(u32),
    Str(u32),
}

#[derive(Clone, Copy)]
pub enum LevelRow {
    Zero,
    Succ(u32),
    Max(u32, u32),
    Imax(u32, u32),
    Param(u32),
}

struct Writer {
    file: BufWriter<File>,
    rows: usize,
}

impl Writer {
    fn new(dir: &Path, name: &str) -> Res<Writer> {
        Ok(Writer { file: BufWriter::with_capacity(1 << 20, File::create(dir.join(name))?), rows: 0 })
    }

    fn push<const N: usize>(&mut self, row: [u32; N]) -> std::io::Result<()> {
        self.rows += 1;
        self.file.write_all(cast_slice(&row))
    }
}

pub struct Packer {
    terms: Writer,
    others: Writer,
    lists: Writer,
    levels: Writer,
    names: Writer,
    decls: Writer,
    text: Writer,
    ends: Writer,
    strings: HashMap<Box<str>, u32>,
    text_size: u64,
}

fn below(id: u32, rows: usize, what: &str) -> Result<(), String> {
    if (id as usize) < rows { Ok(()) } else { Err(format!("{what} {id} is used before it is given")) }
}

fn next(id: u32, rows: usize, what: &str) -> Result<(), String> {
    if id as usize == rows && id < MARK { Ok(()) } else { Err(format!("{what} {id} where {rows} is next")) }
}

impl Packer {
    pub fn new(dir: &Path) -> Res<Packer> {
        let new = |name| Writer::new(dir, name);
        let mut p = Packer {
            terms: new("terms")?,
            others: new("others")?,
            lists: new("lists")?,
            levels: new("levels")?,
            names: new("names")?,
            decls: new("decls")?,
            text: new("text")?,
            ends: new("ends")?,
            strings: HashMap::new(),
            text_size: 0,
        };
        p.levels.push([0, 0, 0])?;
        p.names.push([NONE, 0])?;
        Ok(p)
    }

    fn string(&mut self, s: Box<str>) -> Res<u32> {
        if let Some(&n) = self.strings.get(&s) {
            return Ok(n);
        }
        let n = u32::try_from(self.strings.len())?;
        self.text.file.write_all(s.as_bytes())?;
        self.text_size += s.len() as u64;
        self.ends.push([self.text_size as u32, (self.text_size >> 32) as u32])?;
        self.strings.insert(s, n);
        Ok(n)
    }

    fn list(&mut self, items: &[u32]) -> Res<(u32, u32)> {
        let start = u32::try_from(self.lists.rows)?;
        for &i in items {
            self.lists.push([i])?;
        }
        Ok((start, u32::try_from(items.len())?))
    }

    fn other(&mut self, row: [u32; 4]) -> Res<[u32; 2]> {
        let n = u32::try_from(self.others.rows)?;
        self.others.push(row)?;
        if n < MARK { Ok([n | MARK, MARK]) } else { Err("too many rare terms".into()) }
    }

    fn term(&mut self, expr: Expr) -> Res<[u32; 2]> {
        let rows = self.terms.rows;
        let known = |ids: &[u32]| ids.iter().try_for_each(|&i| below(i, rows, "term"));
        Ok(match expr {
            Expr::App { fun, arg } => {
                known(&[fun, arg])?;
                [fun, arg]
            }
            Expr::Lam { ty, body } => {
                known(&[ty, body])?;
                [ty | MARK, body]
            }
            Expr::Pi { ty, body } => {
                known(&[ty, body])?;
                [ty, body | MARK]
            }
            Expr::Let { ty, value, body } => {
                known(&[ty, value, body])?;
                self.other([0, ty, value, body])?
            }
            Expr::Var(i) => self.other([1, i, 0, 0])?,
            Expr::Sort(l) => {
                below(l, self.levels.rows, "level")?;
                self.other([2, l, 0, 0])?
            }
            Expr::Const { name, levels } => {
                below(name, self.names.rows, "name")?;
                levels.iter().try_for_each(|&l| below(l, self.levels.rows, "level"))?;
                let (start, len) = self.list(&levels)?;
                self.other([3, name, start, len])?
            }
            Expr::Proj { structure, index, of } => {
                known(&[of])?;
                below(structure, self.names.rows, "name")?;
                self.other([4, structure, index, of])?
            }
            Expr::Nat(s) => {
                let s = self.string(s)?;
                self.other([5, s, 0, 0])?
            }
            Expr::Str(s) => {
                let s = self.string(s)?;
                self.other([6, s, 0, 0])?
            }
        })
    }

    pub fn add(&mut self, line: Line) -> Res {
        match line {
            Line::Meta(version) if version == "3.1.0" => {}
            Line::Meta(version) => return Err(format!("format {version}, not 3.1.0").into()),
            Line::Name { id, prefix, part } => {
                next(id, self.names.rows, "name")?;
                below(prefix, self.names.rows, "name")?;
                let s = self.string(match part {
                    Part::Text(s) => s,
                    Part::Number(n) => n.to_string().into(),
                })?;
                self.names.push([prefix, s])?;
            }
            Line::Level { id, level } => {
                next(id, self.levels.rows, "level")?;
                let rows = self.levels.rows;
                self.levels.push(match level {
                    Level::Succ(a) => below(a, rows, "level").map(|()| [1, a, 0])?,
                    Level::Max(a, b) => below(a.max(b), rows, "level").map(|()| [2, a, b])?,
                    Level::Imax(a, b) => below(a.max(b), rows, "level").map(|()| [3, a, b])?,
                    Level::Param(n) => below(n, self.names.rows, "name").map(|()| [4, n, 0])?,
                })?;
            }
            Line::Expr { id, expr } => {
                next(id, self.terms.rows, "term")?;
                let row = self.term(expr)?;
                self.terms.push(row)?;
            }
            Line::Decls(decls) => {
                let first = u32::try_from(self.decls.rows)?;
                for Decl { kind, name, levels, ty, values } in decls {
                    below(name, self.names.rows, "name")?;
                    levels.iter().try_for_each(|&l| below(l, self.names.rows, "name"))?;
                    values.iter().chain([&ty]).try_for_each(|&e| below(e, self.terms.rows, "term"))?;
                    let ((vs, vn), (ls, ln)) = (self.list(&values)?, self.list(&levels)?);
                    self.decls.push([kind as u32, name, ty, first, vs, vn, ls, ln])?;
                }
            }
        }
        Ok(())
    }

    pub fn finish(self) -> Res<String> {
        let sizes = format!(
            "constants {} terms {} (rare {}) names {} strings {} levels {}",
            self.decls.rows, self.terms.rows, self.others.rows, self.names.rows, self.ends.rows, self.levels.rows
        );
        for mut w in [self.terms, self.others, self.lists, self.levels, self.names, self.decls, self.text, self.ends] {
            w.file.flush()?;
        }
        Ok(sizes)
    }
}

/// Reads the compressed export into `dir`, which exists only once all is read. `head`: the file may end early.
pub fn pack(zst: &str, dir: &Path, head: bool) -> Res {
    if dir.exists() {
        return Err(format!("{} exists: remove it to read again", dir.display()).into());
    }
    let part = dir.with_extension("part");
    std::fs::create_dir_all(&part)?;
    let mut packer = Packer::new(&part)?;
    let lines = stream::read(zst, head, &mut |line| packer.add(line))?;
    let sizes = packer.finish()?;
    std::fs::rename(&part, dir)?;
    println!("lines {lines} {sizes}");
    Ok(())
}

/// The part of the export that says what is claimed: every constant, but only its type and, of definitions, the value. Rows of constants, names and
/// levels stay as they are, terms get new numbers.
pub fn cut(dir: &Path, out: &Path) -> Res {
    if out.exists() {
        return Err(format!("{} exists: remove it to cut again", out.display()).into());
    }
    let p = Pack::open(dir)?;
    let part = out.with_extension("part");
    std::fs::create_dir_all(&part)?;
    let count = p.terms.len() / 8;
    let mut keep = vec![0u64; count / 64 + 1];
    let kept = |kind: Kind| kind == Kind::Def;
    for i in 0..p.decls() {
        let d = p.decl(i);
        for &t in [d.ty].iter().chain(if kept(d.kind) { d.values } else { &[] }) {
            keep[t as usize / 64] |= 1 << (t % 64);
        }
    }
    // A term stands after its parts, so one walk backwards finds all.
    for i in (0..count).rev() {
        if keep[i / 64] >> (i % 64) & 1 == 0 { continue; }
        let mut mark = |t: u32| keep[t as usize / 64] |= 1 << (t % 64);
        match p.term(i as u32) {
            Term::App(a, b) | Term::Lam(a, b) | Term::Pi(a, b) => { mark(a); mark(b); }
            Term::Let(a, b, c) => { mark(a); mark(b); mark(c); }
            Term::Proj(_, _, a) => mark(a),
            _ => {}
        }
    }
    let mut before = Vec::with_capacity(keep.len());
    let mut sum = 0u32;
    for w in &keep { before.push(sum); sum += w.count_ones(); }
    let new = |t: u32| before[t as usize / 64] + (keep[t as usize / 64] & ((1 << (t % 64)) - 1)).count_ones();
    let (mut terms, mut others, mut decls) = (Writer::new(&part, "terms")?, Writer::new(&part, "others")?, Writer::new(&part, "decls")?);
    for (k, &w) in keep.iter().enumerate() {
        let mut w = w;
        while w != 0 {
            let i = k as u32 * 64 + w.trailing_zeros();
            w &= w - 1;
            let mut other = |row: [u32; 4]| -> Res<[u32; 2]> { let n = others.rows as u32; others.push(row)?; Ok([n | MARK, MARK]) };
            let row = match p.term(i) {
                Term::App(a, b) => [new(a), new(b)],
                Term::Lam(a, b) => [new(a) | MARK, new(b)],
                Term::Pi(a, b) => [new(a), new(b) | MARK],
                Term::Let(a, b, c) => other([0, new(a), new(b), new(c)])?,
                Term::Var(n) => other([1, n, 0, 0])?,
                Term::Sort(l) => other([2, l, 0, 0])?,
                Term::Const(n, start, len) => other([3, n, start, len])?,
                Term::Proj(s, f, a) => other([4, s, f, new(a)])?,
                Term::Nat(s) => other([5, s, 0, 0])?,
                Term::Str(s) => other([6, s, 0, 0])?,
            };
            terms.push(row)?;
        }
    }
    // Values get lists of their own behind the old ones.
    std::fs::copy(dir.join("lists"), part.join("lists"))?;
    let mut lists = Writer { file: BufWriter::new(File::options().append(true).open(part.join("lists"))?), rows: p.lists.len() / 4 };
    for i in 0..p.decls() {
        let &[kind, name, ty, group, _, len, ls, ln] = Pack::row(&p.decls, i);
        let (start, mut n) = (lists.rows as u32, 0);
        if kept(Kind::ALL[kind as usize]) { n = len; for &v in p.decl(i).values { lists.push([new(v)])?; } }
        decls.push([kind, name, new(ty), group, start, n, ls, ln])?;
    }
    for n in ["levels", "names", "text", "ends"] { std::fs::copy(dir.join(n), part.join(n))?; }
    println!("terms {} of {count}", terms.rows);
    for mut w in [terms, others, decls, lists] { w.file.flush()?; }
    std::fs::rename(&part, out)?;
    Ok(())
}

pub struct Pack {
    terms: Mmap,
    others: Mmap,
    lists: Mmap,
    levels: Mmap,
    names: Mmap,
    decls: Mmap,
    text: Mmap,
    ends: Mmap,
}

pub struct DeclRow<'a> {
    pub kind: Kind,
    pub name: u32,
    pub ty: u32,
    /// The first constant that came in the same line: the inductive type of a constructor or recursor.
    pub group: u32,
    pub values: &'a [u32],
    /// The names of its universe parameters, in the order in which `foo.{u, v}` gives them.
    pub levels: &'a [u32],
}

impl Pack {
    pub fn open(dir: &Path) -> Res<Pack> {
        let map = |name: &str| -> Res<Mmap> {
            let path = dir.join(name);
            let file = File::open(&path).map_err(|e| format!("{}: {e}", path.display()))?;
            // SAFETY: `pack` writes the files once under another name and nothing changes them afterwards.
            Ok(unsafe { Mmap::map(&file)? })
        };
        Ok(Pack { terms: map("terms")?, others: map("others")?, lists: map("lists")?, levels: map("levels")?, names: map("names")?, decls: map("decls")?, text: map("text")?, ends: map("ends")? })
    }

    fn row<const N: usize>(table: &Mmap, i: u32) -> &[u32; N] {
        &cast_slice::<u8, [u32; N]>(table)[i as usize]
    }

    pub fn term(&self, id: u32) -> Term {
        let &[a, b] = Self::row(&self.terms, id);
        match (a & MARK != 0, b & MARK != 0) {
            (false, false) => Term::App(a, b),
            (true, false) => Term::Lam(a & !MARK, b),
            (false, true) => Term::Pi(a, b & !MARK),
            (true, true) => {
                let &[kind, x, y, z] = Self::row(&self.others, a & !MARK);
                match kind {
                    0 => Term::Let(x, y, z),
                    1 => Term::Var(x),
                    2 => Term::Sort(x),
                    3 => Term::Const(x, y, z),
                    4 => Term::Proj(x, y, z),
                    5 => Term::Nat(x),
                    _ => Term::Str(x),
                }
            }
        }
    }

    pub fn level(&self, id: u32) -> LevelRow {
        let &[kind, a, b] = Self::row(&self.levels, id);
        match kind {
            0 => LevelRow::Zero,
            1 => LevelRow::Succ(a),
            2 => LevelRow::Max(a, b),
            3 => LevelRow::Imax(a, b),
            _ => LevelRow::Param(a),
        }
    }

    pub fn list(&self, start: u32, len: u32) -> &[u32] {
        &cast_slice::<u8, u32>(&self.lists)[start as usize..][..len as usize]
    }

    pub fn decls(&self) -> u32 {
        cast_slice::<u8, [u32; 8]>(&self.decls).len() as u32
    }

    pub fn names(&self) -> usize {
        cast_slice::<u8, [u32; 2]>(&self.names).len()
    }

    pub fn decl(&self, i: u32) -> DeclRow<'_> {
        let &[kind, name, ty, group, start, len, ls, ln] = Self::row(&self.decls, i);
        DeclRow { kind: Kind::ALL[kind as usize], name, ty, group, values: self.list(start, len), levels: self.list(ls, ln) }
    }

    pub fn string(&self, i: u32) -> &[u8] {
        let end = |i: u32| {
            let &[low, high] = Self::row(&self.ends, i);
            (u64::from(high) << 32 | u64::from(low)) as usize
        };
        &self.text[if i == 0 { 0 } else { end(i - 1) }..end(i)]
    }

    /// The name with dots, as it stands in source text but without «».
    pub fn name(&self, mut id: u32) -> String {
        let mut parts = vec![];
        while id != 0 {
            let &[prefix, part] = Self::row(&self.names, id);
            parts.push(String::from_utf8_lossy(self.string(part)));
            id = prefix;
        }
        parts.reverse();
        parts.join(".")
    }
}
