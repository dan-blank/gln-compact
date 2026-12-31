//! `export idle`: command lines without effect: a `set_option` that switches a linter or says what holds already, and sections that limit nothing.
use crate::{Res, git::Repo, lakefile::{Libraries, Opts}, options, scopes::{Cmd, Kind, commands, walk}, source};
use std::{collections::{BTreeMap, HashMap}, fmt::Write, fs, path::Path};

struct Answer { gone: Vec<(usize, &'static str)>, depth: Vec<usize>, list: String }
fn idle(t: &str, lib: &Opts) -> Result<Answer, String> {
    let f = source::read("x.lean", t.to_string()); let cs = commands(&f)?; let line = |at: usize| t[..at].matches('\n').count();
    // the command is all there is on its lines
    let whole = |c: &Cmd| { let a = t[..c.start].rfind('\n').map_or(0, |i| i + 1); let b = t[c.end..].find('\n').map_or(t.len(), |i| c.end + i); t[a..c.start].trim().is_empty() && t[c.end..b].trim().is_empty() && !t[c.start..c.end].contains('\n') };
    let v = walk(&cs, lib, &whole, &mut |_, _, _, _| {}).map_err(|(at, e)| format!("{} {e}", line(at) + 1))?;
    let goes: HashMap<usize, &str> = v.iter().filter(|x| x.1 != "depth").copied().collect(); let mut list = String::new();
    for (i, c) in cs.iter().enumerate() {
        let m = if goes.contains_key(&i) { '-' } else { '+' };
        _ = match &c.kind { Kind::Open { names, bare, .. } => writeln!(list, "{m}{}\t{}", if !*bare { 'n' } else { 's' }, names.join("\t")), Kind::End(n) => writeln!(list, "{m}e\t{}", n.join("\t")), Kind::Set(n, v) => writeln!(list, "{m}o\t{n}\t{v}"), Kind::Other(n) => writeln!(list, "{m}c\t{n}") };
    }
    Ok(Answer { gone: v.iter().filter(|x| !matches!(x.1, "in" | "depth")).map(|x| (line(cs[x.0].start), x.1)).collect(), depth: v.iter().filter(|x| x.1 == "depth").map(|x| line(cs[x.0].start) + 1).collect(), list })
}
/// OUT/rows.tsv (file, line, kind, text), OUT/src/FILE for each file that changes, OUT/told.tsv (files left alone, with the reason), OUT/depth.tsv, and
/// OUT/commands.txt: for every changed file its library's options and the command list with a mark on what goes, for the proved checker `Check.lean`.
/// The new text of every file is read again: each command must see the options it saw (`options.rs`), or nothing is written.
pub fn command(repo: &str, revision: &str, out: &str) -> Res {
    let repo = Repo { dir: repo.into() }; let libs = Libraries::read(&repo.git(&["show", &format!("{revision}:lakefile.toml")])?)?; let out = Path::new(out);
    let mut files = repo.files(revision)?; files.sort();
    let done = repo.read(&files, 4, |f, t| {
        if !t.contains("set_option") && !t.contains("section") { return Ok(None) }
        let lib = libs.of(f).1; let v = match idle(&t, lib) { Ok(v) => v, Err(e) => return Ok(Some((e, None))) };
        if v.gone.is_empty() && v.depth.is_empty() { return Ok(None) }
        let gone: HashMap<usize, &str> = v.gone.iter().copied().collect(); let new: String = t.split_inclusive('\n').enumerate().filter(|(i, _)| !gone.contains_key(i)).map(|x| x.1).collect();
        let (a, b) = (options::read(&t, lib)?, options::read(&new, lib)?); let (rows, _, lost, more) = options::compare(&a, &b);
        if !rows.is_empty() || !lost.is_empty() || !more.is_empty() { return Err(format!("{f}: a command would see other options: {}", rows.join("; "))) }
        Ok(Some((String::new(), Some((t, new, v)))))
    })?;
    let (mut rows, mut told, mut lists, mut depths) = (String::new(), String::new(), String::new(), String::new()); let mut sum: BTreeMap<&str, usize> = BTreeMap::new(); let mut change = 0;
    let done: Vec<_> = done.into_iter().collect::<Result<_, String>>()?; fs::create_dir_all(out)?;
    for ((f, _), x) in files.iter().zip(done) {
        let Some((e, x)) = x else { continue }; let Some((t, new, v)) = x else { writeln!(told, "{f}\t{e}")?; continue }; let line = |i: usize| t.lines().nth(i).unwrap_or("");
        for d in &v.depth { writeln!(depths, "{f}\t{d}\t{}", line(d - 1))? }
        if v.gone.is_empty() { continue } change += 1;
        for (i, k) in &v.gone { *sum.entry(k).or_default() += 1; writeln!(rows, "{f}\t{}\t{k}\t{}", i + 1, line(*i))? }
        writeln!(lists, "f\t{f}\t{}", libs.of(f).1.iter().map(|(n, v)| format!("{n}={v}")).collect::<Vec<_>>().join("\t"))?; lists += &v.list;
        let p = out.join("src").join(f); fs::create_dir_all(p.parent().ok_or("a file without a folder")?)?; fs::write(p, new)?;
    }
    for (n, x) in [("rows.tsv", &rows), ("told.tsv", &told), ("commands.txt", &lists), ("depth.tsv", &depths)] { fs::write(out.join(n), x)? }
    println!("files that change {change}, left alone and told {}, options that stay for the recursion depth {}", told.lines().count(), depths.lines().count()); for (k, n) in sum { println!("{n}\t{k}") } Ok(())
}

/// For each file of LIST what holds before every command (headers, options, recursion depth), from empty options, to compare with Lean's own (`State.lean`).
pub fn state(root: &str, list: &str) -> Res {
    for p in fs::read_to_string(list)?.lines() {
        let f = source::read(p, fs::read_to_string(Path::new(root).join(p))?); println!("FILE {p}"); let mut s = String::new();
        let r = commands(&f).and_then(|cs| walk(&cs, &Opts::new(), &|_| false, &mut |c, h, o, d| _ = writeln!(s, "{}\t{}\t{}\t{d}", c.start, h[1..].join("/"), o.iter().map(|(n, v)| format!("{n}={v}")).collect::<Vec<_>>().join(" "))).map_err(|e| e.1));
        print!("{s}"); if let Err(e) = r { println!("TOLD {e}") }
    }
    Ok(())
}

#[cfg(test)] mod traps { use super::*; use crate::lakefile::Libraries;
    fn opts() -> Opts { [("autoImplicit".to_string(), "false".to_string()), ("maxHeartbeats".into(), "4000000".into())].into() }
    fn go(t: &str) -> Vec<usize> { idle(t, &opts()).map_or(vec![0], |a| a.gone.iter().map(|x| x.0 + 1).collect()) }
    #[test] fn one_line() { // 31 Dec 2026: DualMonoidal.lean 133 and ComapValuationSubring.lean 203
        assert_eq!(go("section\nnamespace A p2m_export \"A\" \"x\" end A\nset_option maxRecDepth 9\nend\nsection\nset_option maxRecDepth 9\nend\n"), [] as [usize; 0]);
        assert_eq!(go("section A\nset_option backward.x false\nnamespace X p2m_export \"X\" \"y\" end X\ntheorem a : b := c\nend A\nsection B\nset_option backward.x false\ntheorem d : b := c\nend B\n"), [] as [usize; 0]);
        assert_eq!(go("section\nnamespace F.S\nsection Roots\nnamespace A p2m_export \"A\" \"P\" namespace P p2m_export \"A.P\" \"ord\" end P\np2m_open_scoped \"A A.P\" in\ntheorem a : b := c\nend A\nend Roots\nend S\nend F\nend\n"), [1, 3, 8, 11]);
        assert_eq!(go("section A\nnamespace X\nend A\n"), [0]); assert_eq!(go("noncomputable section\nset_option autoImplicit false\n"), [2]); assert_eq!(go("end\n"), [0]); assert_eq!(go("section A\nend\n"), [0]);
    }
    #[test] fn depth() { // `end` does not bring the old depth back, the next set_option does
        assert_eq!(go("set_option maxRecDepth 9 in\ntheorem a : b := c\nset_option autoImplicit false\ntheorem d : b := c\n"), [] as [usize; 0]);
        assert_eq!(go("set_option maxRecDepth 9 in\ntheorem a : b := c\nset_option maxRecDepth 512\nset_option autoImplicit false\n"), [4]);
    }
    #[test] fn old_traps() { let none: [usize; 0] = [];
        assert_eq!(go("set_option autoImplicit false\n"), [1]); assert_eq!(go("set_option autoImplicit true\nset_option autoImplicit false\n"), none);
        assert_eq!(go("section\nset_option maxHeartbeats 1\nend\nset_option maxHeartbeats 4_000_000\n"), [4]);
        assert_eq!(go("section\nset_option maxHeartbeats 1\ntheorem a : b := c\nset_option maxHeartbeats 1\nend\nset_option maxHeartbeats 1\n"), [4]);
        assert_eq!(go("set_option maxHeartbeats 9 in\nset_option maxHeartbeats 4000000 in\ntheorem a : b := c\n"), none);
        assert_eq!(go("set_option maxHeartbeats 9 in\ntheorem a : b := c\nset_option maxHeartbeats 4000000 in\ntheorem d : b := c\n"), [3]);
        assert_eq!(go("/-\nset_option autoImplicit false\n-/\n"), none); assert_eq!(go("set_option autoImplicit false -- why\n"), none);
        assert_eq!(go("section A\ntheorem a : b := c\nend A\n"), [1, 3]); assert_eq!(go("section\nvariable (x : b)\nend\n"), none); assert_eq!(go("section\nopen X in\ntheorem a : b := c\nend\n"), [1, 4]);
        assert_eq!(go("section\n@[local simp] theorem a : b := c\nend\n"), none); assert_eq!(go("section\nlocal notation \"a\" => b\nend\n"), none); assert_eq!(go("noncomputable section\ndef a := b\nend\n"), none);
        assert_eq!(go("section\nopen X in\n@[local simp] theorem a : b := c\nend\n"), none); // `local` behind `in` reaches the scope outside
        assert_eq!(go("namespace X\nend X\n"), none); assert_eq!(go("section\nset_option linter.all false\ndef a := b\nend\n"), [1, 2, 4]);
        assert_eq!(go("namespace A.B\nset_option maxHeartbeats 1\nend B\nset_option maxHeartbeats 1\nend A\n"), none); assert_eq!(go("section\nmutual\ndef a := b\nend\nvariable (x : b)\nend\n"), none);
        assert_eq!(go("section\nfoo_bar x\nend\n"), [0]);
    }
    #[test] fn another_library() { // 31 Dec 2026: `Kummer/PowerIndex.lean`; 463 more places in gln
        let l = Libraries::read("[[lean_lib]]\nname = \"low\"\nroots = [\"F\"]\nleanOptions = [{name = \"maxSynthPendingDepth\", value = 3}]\n[[lean_lib]]\nname = \"high\"\nroots = [\n  \"F.A\",\n  \"F.N\",\n]\n[[lean_lib]]\nname = \"one\"\nglobs = [\n  \"F.N.One\",\n]\nleanOptions = [{name = \"maxSynthPendingDepth\", value = 3}]\n").unwrap();
        let t = "set_option maxSynthPendingDepth 3 in\ntheorem a : b := c\n"; let n = |p: &str, t: &str| idle(t, l.of(p).1).unwrap().gone.len();
        assert_eq!([n("F/B.lean", t), n("F/N/P.lean", t), n("F/N/One.lean", t)], [1, 0, 1]);
        assert_eq!(n("F/N/P.lean", &format!("section\nset_option maxSynthPendingDepth 3\n{t}end\n")), 1); // an outer scope sets the same: only the inner one goes
    }
}
