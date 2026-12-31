//! The order in which Lean loads files: depth first, a file after what it imports (`importModulesCore`). Rival instances and `simp` theorems are
//! tried in this order, so a file that goes must not change it for those that stay: its imports come in its place (`without_gone`). Any other
//! change of an import line can change the order; `changed` finds the files where it does. The theorems: LoadOrder.lean, next to this crate.
use auto_general::Res;
use std::{collections::{BTreeMap, HashMap, HashSet}, fs, ops::Range};

/// An `import` command of a file.
#[derive(Clone, Debug, PartialEq)]
pub struct Import {
    /// As it is written, with « ».
    pub name: String,
    pub public: bool,
    pub meta: bool,
    pub all: bool,
    /// The whole line.
    pub at: Range<usize>,
}

impl Import {
    pub fn module(&self) -> String {
        self.name.replace(['«', '»'], "")
    }

    fn line(&self, module: bool) -> String {
        let word = |on: bool, w: &'static str| if on && module { w } else { "" };
        format!("{}{}import {}{}\n", word(self.public, "public "), word(self.meta, "meta "), word(self.all, "all "), self.name)
    }
}

/// Is the file a `module`, and its imports: nothing below the first other command counts, and no comment.
pub fn header(text: &str) -> (bool, Vec<Import>) {
    let (mut module, mut out, mut at, mut deep) = (false, vec![], 0, 0i32);
    for l in text.split_inclusive('\n') {
        let (start, t) = (at, l.trim());
        at += l.len();
        if deep > 0 || t.starts_with("/-") {
            deep = (deep + t.matches("/-").count() as i32 - t.matches("-/").count() as i32).max(0);
            continue;
        }
        if t.is_empty() || t.starts_with("--") || t == "prelude" {
            continue;
        }
        let words: Vec<&str> = t.split_whitespace().collect();
        if words[0] == "module" && words.get(1).is_none_or(|w| w.starts_with("--") || w.starts_with("/-")) {
            module = true;
            continue;
        }
        let Some(k) = words.iter().position(|w| *w == "import").filter(|&k| words[..k].iter().all(|w| matches!(*w, "public" | "meta"))) else { break };
        let all = words.get(k + 1) == Some(&"all");
        let Some(name) = words.get(k + 1 + all as usize) else { break };
        out.push(Import { name: name.to_string(), public: !module || words[..k].contains(&"public"), meta: words[..k].contains(&"meta"), all, at: start..at });
    }
    (module, out)
}

/// Which file loads which, with those of other packages as far as their text is there.
#[derive(Clone, Default)]
pub struct Loads {
    index: HashMap<String, u32>,
    names: Vec<String>,
    /// With what the line says: `SHOWN`, `META`, `ALL`.
    imports: Vec<Vec<(u32, u8)>>,
    module: Vec<bool>,
    /// Files of the tree, not of other packages.
    ours: Vec<bool>,
}

/// `public`, or the file is no `module`.
const SHOWN: u8 = 1;
const META: u8 = 2;
const ALL: u8 = 4;
/// Its declarations are loaded, not only its code.
const DATA: u8 = 8;

/// The files loaded so far, in order.
struct Order {
    mark: Vec<u32>,
    /// How a file is loaded, if one that is a `module` is compiled.
    how: Vec<u8>,
    round: u32,
    order: Vec<u32>,
}

impl Order {
    fn new(n: usize) -> Order {
        Order { mark: vec![0; n], how: vec![0; n], round: 0, order: vec![] }
    }

    fn clear(&mut self) {
        self.round += 1;
        self.order.clear();
    }

    fn has(&self, m: u32) -> bool {
        self.mark[m as usize] == self.round
    }
}

impl Loads {
    fn at(&mut self, m: &str) -> u32 {
        if let Some(&i) = self.index.get(m) {
            return i;
        }
        self.index.insert(m.into(), self.names.len() as u32);
        self.names.push(m.into());
        self.imports.push(vec![]);
        self.module.push(false);
        self.ours.push(false);
        self.names.len() as u32 - 1
    }

    fn put(&mut self, m: &str, text: &str, ours: bool) {
        let ((module, lines), i) = (header(text), self.at(m) as usize);
        self.imports[i] = lines.iter().map(|l| (self.at(&l.module()), l.public as u8 * SHOWN | l.meta as u8 * META | l.all as u8 * ALL)).collect();
        (self.module[i], self.ours[i]) = (module, ours);
    }

    /// `below`: folders with the sources of other packages and of Lean. One that is not there costs lines, never the order.
    pub fn read<'a>(files: impl Iterator<Item = &'a String>, text: impl Fn(&str) -> Res<String>, below: &[String]) -> Res<Loads> {
        let mut out = Loads::default();
        for top in below {
            out.folder(top, "");
        }
        for m in files {
            out.put(m, &text(m)?, true);
        }
        Ok(out)
    }

    fn folder(&mut self, at: &str, name: &str) {
        for f in fs::read_dir(at).into_iter().flatten().flatten() {
            let (n, path) = (f.file_name().to_string_lossy().to_string(), format!("{at}/{}", f.file_name().to_string_lossy()));
            if n.starts_with('.') {
            } else if let Some(m) = n.strip_suffix(".lean") {
                self.put(&format!("{name}{m}"), &fs::read_to_string(path).unwrap_or_default(), false);
            } else if f.path().is_dir() {
                self.folder(&path, &format!("{name}{n}."));
            }
        }
    }

    /// The same with these texts, and without the files that are gone.
    pub fn with<'a>(&self, texts: impl Iterator<Item = (&'a str, &'a str)>, gone: &HashSet<String>) -> Loads {
        let mut out = self.clone();
        texts.for_each(|(m, t)| out.put(m, t, true));
        for i in gone.iter().filter_map(|m| self.index.get(m)) {
            (out.imports[*i as usize], out.ours[*i as usize]) = (vec![], false);
        }
        out
    }

    /// Loads `m` and all below it, as for a file that is no `module`.
    fn load(&self, m: u32, o: &mut Order) {
        if o.has(m) {
            return;
        }
        o.mark[m as usize] = o.round;
        let mut open = vec![(m, 0)];
        while let Some((n, k)) = open.last_mut() {
            match self.imports[*n as usize].get(*k) {
                Some(&(i, _)) => {
                    *k += 1;
                    if !o.has(i) {
                        o.mark[i as usize] = o.round;
                        open.push((i, 0));
                    }
                }
                None => {
                    o.order.push(*n);
                    open.pop();
                }
            }
        }
    }

    /// Everything below `m`, in order, as for a file that is no `module`.
    fn whole(&self, m: u32, o: &mut Order) {
        o.clear();
        self.imports[m as usize].iter().for_each(|i| self.load(i.0, o));
    }

    /// What Lean loads when it compiles `m`, in order. For a `module` that is `go` in `importModulesCore` with the level `exported`: a line that is
    /// not `public` counts only where `import all` leads, `meta` brings the code of everything below, and a file that is asked for with more than
    /// before is gone through once more.
    fn compiled(&self, m: u32, o: &mut Order) {
        if !self.module[m as usize] {
            return self.whole(m, o);
        }
        o.clear();
        // the file, its next line, how it is loaded, and is it there for the first time?
        let mut open = vec![(m, 0, SHOWN | ALL | DATA, false)];
        while let Some((n, k, how, first)) = open.last_mut() {
            let Some(&(i, line)) = self.imports[*n as usize].get(*k) else {
                if *first { o.order.push(*n) }
                open.pop();
                continue;
            };
            *k += 1;
            let mut new = *how & line & (SHOWN | ALL) | *how & META;
            if *how & DATA > 0 && (line & SHOWN > 0 || *how & ALL > 0) {
                new |= DATA | line & META;
            }
            if new & (DATA | META | ALL) == 0 {
                continue;
            }
            let first = !o.has(i);
            if !first {
                new |= o.how[i as usize];
                if new == o.how[i as usize] {
                    continue;
                }
            }
            (o.mark[i as usize], o.how[i as usize]) = (o.round, new);
            open.push((i, 0, new, first));
        }
    }
}

/// The text with every import of a file that is gone replaced, in its place, by what that file imported (again for those that are gone too). What
/// is loaded there already is left out, and so is what the next line loads first in any case: neither changes the order.
/// `before`: the files before any went; `lines`: the imports of a file that is gone.
pub fn without_gone(text: &str, gone: &HashSet<String>, before: &Loads, lines: impl Fn(&str) -> Res<Vec<Import>>) -> Res<String> {
    let (module, own) = header(text);
    if !own.iter().any(|i| gone.contains(&i.module())) {
        return Ok(text.into());
    }
    // the imports in their new order, each with: is it new, and may it be left out where it changes no order? In a `module` only what a file that
    // is gone did not show: what one import shows is not what another one shows.
    let mut all: Vec<(Import, bool, bool)> = vec![];
    for i in own {
        let mut todo = vec![(i, false, false)];
        while let Some((i, new, free)) = todo.pop() {
            if !gone.contains(&i.module()) {
                all.push((i, new, free));
                continue;
            }
            let inner = lines(&i.module())?.into_iter().map(|x| {
                let free = free || !module || !x.public && !i.all;
                (Import { public: i.public && x.public, meta: i.meta || x.meta, all: i.all && x.all, at: i.at.clone(), name: x.name }, true, free)
            });
            todo.extend(inner.rev());
        }
    }
    let mut stays = vec![true; all.len()];
    if module {
        // else only the same line twice is too much
        for k in 0..all.len() {
            let shows = |a: &Import, b: &Import| a.name == b.name && a.public >= b.public && a.meta >= b.meta && a.all >= b.all;
            stays[k] = !all[k].1 || !all[..k].iter().any(|a| shows(&a.0, &all[k].0));
        }
    }
    let id: Vec<Option<u32>> = all.iter().map(|i| before.index.get(&i.0.module()).copied()).collect();
    let (mut o, mut other) = (Order::new(before.names.len()), Order::new(before.names.len()));
    o.clear();
    let is_gone: HashSet<u32> = gone.iter().filter_map(|g| before.index.get(g)).copied().collect();
    let mut k = 0;
    while k < all.len() {
        let (Some(m), from) = (id[k], o.order.len()) else {
            k += 1;
            continue;
        };
        if o.has(m) {
            stays[k] &= !all[k].2;
            k += 1;
            continue;
        }
        // `other` is what was loaded before this line
        other.clear();
        o.order.iter().for_each(|&x| other.mark[x as usize] = other.round);
        before.load(m, &mut o);
        let next = (k + 1..all.len()).find(|&j| id[j].is_some_and(|j| !o.has(j)));
        if let Some(j) = next.filter(|&j| all[k..j].iter().all(|i| i.2)) {
            let kept = |v: &[u32]| v.iter().copied().filter(|x| !is_gone.contains(x)).collect::<Vec<_>>();
            let mine = kept(&o.order[from..]);
            before.load(id[j].unwrap_or(m), &mut other);
            if kept(&other.order).starts_with(&mine) {
                stays[k..j].fill(false);
                k = j;
                o.order[from..].iter().for_each(|&x| o.mark[x as usize] = 0);
                o.order.truncate(from);
                continue;
            }
        }
        k += 1;
    }
    let mut out = String::new();
    let mut at = 0;
    for l in header(text).1 {
        out += &text[at..l.at.start];
        at = l.at.end;
        for (i, ..) in all.iter().zip(&stays).filter(|x| *x.1 && x.0.0.at == l.at).map(|x| x.0) {
            if !gone.contains(&l.module()) {
                out += &text[l.at.clone()];
            } else {
                out += &i.line(module);
            }
        }
    }
    Ok(out + &text[at..])
}

/// The files that stay and load the others in another order, each with two of them that change places; or load one more (`+`), or one less (`-`).
/// A file is looked at when its own import lines are others, or when it imports one, directly or not, below which something changed: for the rest
/// nothing can change (LoadOrder.lean, `unchanged`). That holds where everything is loaded; what a `module` loads is counted for each of them.
pub fn changed(before: &Loads, after: &Loads) -> BTreeMap<String, String> {
    let ours: Vec<u32> = (0..after.names.len() as u32).filter(|&i| after.ours[i as usize] && before.ours.get(i as usize) == Some(&true)).collect();
    let mut users = vec![vec![]; after.names.len()];
    ours.iter().for_each(|&u| after.imports[u as usize].iter().for_each(|i| users[i.0 as usize].push(u)));
    let mut todo: Vec<u32> = ours.iter().copied().filter(|&i| before.imports[i as usize] != after.imports[i as usize] || before.module[i as usize] != after.module[i as usize]).collect();
    let (mut seen, mut out): (HashSet<u32>, _) = (todo.iter().copied().collect(), BTreeMap::new());
    let (mut x, mut y, mut place) = (Order::new(before.names.len()), Order::new(after.names.len()), vec![0; after.names.len()]);
    let mut differ = |f: u32, walk: fn(&Loads, u32, &mut Order)| {
        walk(before, f, &mut x);
        walk(after, f, &mut y);
        let name = |i: u32| after.names[i as usize].as_str();
        y.order.iter().enumerate().for_each(|(k, &i)| place[i as usize] = k);
        let mut last: Option<u32> = None;
        for &i in x.order.iter().filter(|&&i| after.ours[i as usize] || !before.ours[i as usize]) {
            if !y.has(i) {
                return Some(format!("- {}", name(i)));
            }
            if let Some(l) = last.filter(|&l| place[l as usize] > place[i as usize]) {
                return Some(format!("{} before {}", name(i), name(l)));
            }
            last = Some(i);
        }
        y.order.iter().find(|&&i| i as usize >= before.names.len() || !x.has(i)).map(|&i| format!("+ {}", name(i)))
    };
    let named = |f: u32| after.names[f as usize].clone();
    while let Some(f) = todo.pop() {
        if let Some(why) = differ(f, Loads::whole) {
            if !after.module[f as usize] {
                out.insert(named(f), why);
            }
            todo.extend(users[f as usize].iter().filter(|&&u| seen.insert(u)));
        }
    }
    for f in ours.into_iter().filter(|&f| after.module[f as usize]) {
        if let Some(why) = differ(f, Loads::compiled) {
            out.insert(named(f), why);
        }
    }
    out
}

/// `auto order OLD NEW [PACKAGE..]`: the same for any two texts of a repository, whoever changed them.
pub fn command(old: &str, new: &str, below: &[String]) -> Res {
    let read = |top: &str| {
        let mut out = Loads::default();
        below.iter().for_each(|b| out.folder(b, ""));
        let first = out.names.len();
        out.folder(top, "");
        (first..out.names.len()).for_each(|i| out.ours[i] = fs::exists(format!("{top}/{}.lean", out.names[i].replace('.', "/"))).unwrap_or(false));
        out
    };
    let (before, there) = (read(old), read(new));
    // the numbers of the old one, with the lines of the new one
    let mut after = before.clone();
    for i in 0..there.names.len() {
        let j = after.at(&there.names[i]) as usize;
        let lines = there.imports[i].iter().map(|x| (after.at(&there.names[x.0 as usize]), x.1)).collect();
        (after.imports[j], after.module[j], after.ours[j]) = (lines, there.module[i], there.ours[i]);
    }
    for i in 0..before.names.len() {
        if before.ours[i] && !there.index.get(&before.names[i]).is_some_and(|&j| there.ours[j as usize]) {
            (after.imports[i], after.ours[i]) = (vec![], false);
        }
    }
    let out = changed(&before, &after);
    out.iter().for_each(|(m, why)| println!("{m}\t{why}"));
    let own = out.keys().filter(|m| { let i = before.index[*m] as usize; before.imports[i] != after.imports[i] }).count();
    eprintln!("{} files load the others in another order; {own} of them have other import lines", out.len());
    Ok(())
}

/// `auto loads TREE FILES [PACKAGE..]`: what Lean loads for each of the modules in FILES, in order, one line each; FILES `-`: the header of every file.
pub fn loads(top: &str, files: &str, below: &[String]) -> Res {
    let mut all = Loads::default();
    below.iter().chain([&top.to_string()]).for_each(|b| all.folder(b, ""));
    if files == "-" {
        for i in 0..all.names.len() {
            let lines: Vec<String> = all.imports[i].iter().map(|l| format!("{}{}", l.1, all.names[l.0 as usize])).collect();
            println!("{}\t{}\t{}", all.names[i], all.module[i], lines.join(" "));
        }
        return Ok(());
    }
    let mut o = Order::new(all.names.len());
    for m in fs::read_to_string(files).map_err(|e| format!("{files}: {e}"))?.lines() {
        let i = all.index.get(m).ok_or_else(|| format!("{m}: not there"))?;
        all.compiled(*i, &mut o);
        println!("{m}\t{}", o.order.iter().map(|&i| all.names[i as usize].as_str()).collect::<Vec<_>>().join(" "));
    }
    Ok(())
}

/// The folders with the sources that belong to the compiled files of other packages, and to `lean`.
pub fn sources(packages: &[String], lean: &str) -> Vec<String> {
    let own = lean.strip_suffix("/bin/lean").map(|l| format!("{l}/src/lean"));
    packages.iter().filter_map(|p| p.trim_end_matches('/').strip_suffix("/.lake/build/lib/lean").map(String::from)).chain(own).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn cure(files: &[(&str, &str)], gone: &[&str], user: &str) -> String {
        let texts: HashMap<String, String> = files.iter().map(|x| (x.0.to_string(), x.1.replace("; ", "\n") + "\n")).collect();
        let gone: HashSet<String> = gone.iter().map(|x| x.to_string()).collect();
        let before = Loads::read(texts.keys(), |m| Ok(texts[m].clone()), &[]).unwrap();
        let new: Vec<(String, String)> = texts.iter().filter(|x| !gone.contains(x.0)).map(|(m, t)| (m.clone(), without_gone(t, &gone, &before, |g| Ok(header(&texts[g]).1)).unwrap())).collect();
        let after = before.with(new.iter().map(|x| (x.0.as_str(), x.1.as_str())), &gone);
        assert_eq!(changed(&before, &after), BTreeMap::new());
        new.into_iter().find(|x| x.0 == user).unwrap().1.trim_end().replace('\n', "; ")
    }

    #[test]
    fn in_its_place() {
        let f = [("B", ""), ("C", ""), ("D", "import C"), ("A", "import D; import B"), ("Z", "import B; import C"), ("U", "/- import Z -/; import A; import C; x"), ("V", "import B; import A; import Z")];
        assert_eq!(cure(&f, &["A"], "U"), "/- import Z -/; import D; import B; import C; x");
        assert_eq!(cure(&f, &["A", "D"], "U"), "/- import Z -/; import C; import B; import C; x");
        // B is there already; what is left out comes with the next line
        assert_eq!(cure(&f, &["A", "D"], "V"), "import B; import Z");
        assert_eq!(cure(&[("B", ""), ("A", "import B"), ("U", "import A; y")], &["A"], "U"), "import B; y");
        assert_eq!(cure(&[("A", ""), ("U", "import A; y")], &["A"], "U"), "y");
    }

    #[test]
    fn not_what_comes_later() {
        // P is loaded by the last line too, but later: without its own line X would come first
        let f = [("P", ""), ("X", ""), ("G", "import P"), ("Q", "import X; import P"), ("U", "import G; import Q")];
        assert_eq!(cure(&f, &["G"], "U"), "import P; import Q");
        let f = [("P", ""), ("X", ""), ("G", "import P"), ("Q", "import P; import X"), ("U", "import G; import Q")];
        assert_eq!(cure(&f, &["G"], "U"), "import Q");
    }

    #[test]
    fn words_of_an_import() {
        let f = [("B", "module"), ("C", "module"), ("A", "module; public import B; public meta import C"), ("U", "module; import A"), ("V", "module; public import A; public import B")];
        assert_eq!(cure(&f, &["A"], "U"), "module; import B; meta import C");
        assert_eq!(cure(&f, &["A"], "V"), "module; public import B; public meta import C; public import B");
        // A did not show B: U did not see it, and what stands above has it from D in any case; without D the line must stay, and U is told
        let f = [("B", "module"), ("D", "module; import B"), ("A", "module; import B"), ("U", "module; import A; import D")];
        assert_eq!(cure(&f, &["A"], "U"), "module; import D");
        assert_eq!(header("prelude\nmodule -- x\npublic import all «B-c».D -- y\nimport E\n\n/- a\nimport F -/\nopen X\nimport G\n").1.iter().map(|i| (i.module(), i.public, i.all)).collect::<Vec<_>>(), [("B-c.D".to_string(), true, true), ("E".to_string(), false, false)]);
    }

    #[test]
    fn a_line_that_goes_is_told() {
        let texts = [("A", ""), ("B", ""), ("M", "import A\nimport B\n"), ("U", "import B\nimport M\n"), ("W", "import M\nimport B\n")];
        let names: Vec<String> = texts.iter().map(|t| t.0.to_string()).collect();
        let before = Loads::read(names.iter(), |m| Ok(texts.iter().find(|t| t.0 == m).unwrap().1.into()), &[]).unwrap();
        let after = before.with([("M", "import B\nimport A\n")].into_iter(), &HashSet::new());
        assert_eq!(changed(&before, &after).into_iter().collect::<Vec<_>>(), [("M".to_string(), "B before A".to_string()), ("W".to_string(), "B before A".to_string())]);
        let less = before.with([("M", "import B\n")].into_iter(), &HashSet::new());
        assert_eq!(changed(&before, &less).into_iter().map(|x| x.1).collect::<Vec<_>>(), ["- A", "- A", "- A"]);
    }

    #[test]
    fn a_module_loads_what_its_lines_say() {
        let texts = [("C", "module\n"), ("I", "module\n"), ("H", "module\nimport C\npublic import I\n"), ("M", "module\nimport H\n"), ("A", "module\nimport all H\n"), ("T", "module\nmeta import H\n"), ("D", "module\nimport H\nimport all H\n"), ("P", "import H\n")];
        let names: Vec<String> = texts.iter().map(|t| t.0.to_string()).collect();
        let all = Loads::read(names.iter(), |m| Ok(texts.iter().find(|t| t.0 == m).unwrap().1.into()), &[]).unwrap();
        let mut o = Order::new(all.names.len());
        let mut of = |m: &str| { all.compiled(all.index[m], &mut o); o.order.iter().map(|&i| all.names[i as usize].as_str()).collect::<String>() };
        // C is hidden in H: only `all`, `meta` or a file that is no `module` brings it; for D it comes when H is there already
        assert_eq!(["M", "A", "T", "D", "P"].map(&mut of), ["IH", "CIH", "CIH", "IHC", "CIH"]);
    }
}
