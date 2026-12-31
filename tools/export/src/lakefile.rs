//! The options that a `lakefile.toml` sets for a module, by Lake's own rule (`Package.findModule?`, `LeanLib.leanOptions`, Lean 4.34.1).
//! Read as TOML and never by lines: gln has lists over several lines, and what a reader by lines overlooks gives a module another library's options (31 Dec 2026).
//! What is not understood is an error, never an empty answer.
use crate::Res;
use std::collections::BTreeMap;
use toml::{Table, Value};

pub type Opts = BTreeMap<String, String>;

struct Library { name: String, roots: Vec<String>, globs: Vec<String>, opts: Opts }

pub struct Libraries { all: Vec<Library>, none: Opts }

/// Numbers without `_`; everything else as it stands.
pub fn normal(v: &str) -> String { if v.starts_with(|c: char| c.is_ascii_digit()) { v.replace('_', "") } else { v.into() } }

fn under(root: &str, module: &str) -> bool { module.strip_prefix(root).is_some_and(|r| r.is_empty() || r.starts_with('.')) }

/// `A` one module, `A.+` all below it, `A.*` both.
fn matches(glob: &str, module: &str) -> bool {
    if let Some(g) = glob.strip_suffix(".*") { under(g, module) } else if let Some(g) = glob.strip_suffix(".+") { g != module && under(g, module) } else { glob == module }
}

fn strings(t: &Table, key: &str) -> Res<Option<Vec<String>>> {
    let Some(v) = t.get(key) else { return Ok(None) };
    let list = match v { Value::Array(a) => a.iter().map(|x| x.as_str().map(String::from)).collect(), Value::String(s) => Some(vec![s.clone()]), _ => None };
    Ok(Some(list.ok_or(format!("lakefile: {key} is not a list of names"))?))
}

/// Adds the options of a package or library; what comes later wins.
fn add(t: &Table, opts: &mut Opts) -> Res {
    let mut put = |n: &str, v: String| { opts.insert(n.trim_start_matches("weak.").into(), v); };
    let value = |v: &Value| match v { Value::Boolean(b) => Ok(b.to_string()), Value::Integer(i) => Ok(i.to_string()), Value::String(s) => Ok(format!("\"{s}\"")), _ => Err(format!("lakefile: the value {v} of an option")) };
    match t.get("leanOptions") {
        None => {}
        Some(Value::Array(a)) => for o in a { match (o.get("name").and_then(Value::as_str), o.get("value")) { (Some(n), Some(v)) => put(n, value(v)?), _ => return Err(format!("lakefile: the option {o}").into()) } },
        Some(Value::Table(o)) => for (n, v) in o { put(n, value(v)?) },
        Some(v) => return Err(format!("lakefile: leanOptions = {v}").into()),
    }
    for key in ["weakLeanArgs", "moreLeanArgs"] {
        for a in strings(t, key)?.into_iter().flatten() { if let Some(d) = a.strip_prefix("-D") { let (n, v) = d.trim().split_once('=').ok_or(format!("lakefile: {a}"))?; put(n, normal(v)) } }
    }
    Ok(())
}

impl Libraries {
    pub fn read(text: &str) -> Res<Libraries> {
        let file: Table = text.parse()?;
        let mut whole = Opts::new(); add(&file, &mut whole)?;
        let mut all = vec![];
        for l in file.get("lean_lib").and_then(Value::as_array).into_iter().flatten() {
            let l = l.as_table().ok_or("lakefile: a lean_lib that is no table")?;
            let name = l.get("name").and_then(Value::as_str).ok_or("lakefile: a lean_lib without a name")?.to_string();
            let roots = strings(l, "roots")?.unwrap_or(vec![name.clone()]); let globs = strings(l, "globs")?.unwrap_or(roots.clone());
            let mut opts = whole.clone(); add(l, &mut opts)?;
            all.push(Library { name, roots, globs, opts });
        }
        Ok(Libraries { all, none: whole })
    }

    fn find(&self, module: &str) -> Option<&Library> {
        self.all.iter().rev().find(|l| l.globs.iter().any(|g| matches(g, module)) || l.roots.iter().any(|r| under(r, module) && l.globs.iter().any(|g| matches(g, r))))
    }

    /// Of a file `A/B.lean`: the name of its library (`-`: none) and what holds at its first line.
    pub fn of(&self, path: &str) -> (&str, &Opts) {
        let module = path.trim_end_matches(".lean").replace('/', ".");
        self.find(&module).map_or(("-", &self.none), |l| (&l.name, &l.opts))
    }
}

#[cfg(test)]
mod traps {
    use super::*;
    const LAKE: &str = "[[lean_lib]]\nname = \"low\"\nroots = [\"F\"]\nglobs = [\"F\"]\nleanOptions = [{name = \"maxSynthPendingDepth\", value = 3}]\n\
        [[lean_lib]]\nname = \"high\"\nroots = [\n  \"F.Algebra\",\n  \"F.Number\",\n]\nglobs = [\n  \"F.Algebra\",\n  \"F.Number\",\n]\nleanOptions = [\n  {name = \"weak.autoImplicit\", value = false},\n]\n\
        [[lean_lib]]\nname = \"one\"\nglobs = [\"F.Number.One\"]\nleanOptions = {maxHeartbeats = 4_000_000}\n";
    #[test]
    fn a_list_over_several_lines() { // 31 Dec 2026: s12_L1 of gln, `Kummer/PowerIndex.lean`
        let l = Libraries::read(LAKE).unwrap(); let show = |p: &str| { let (n, o) = l.of(p); format!("{n} {o:?}") };
        assert_eq!(show("F/Number/Kummer.lean"), "high {\"autoImplicit\": \"false\"}");
        assert_eq!(show("F/Other.lean"), "low {\"maxSynthPendingDepth\": \"3\"}"); assert_eq!(show("F/Numbers.lean"), "low {\"maxSynthPendingDepth\": \"3\"}");
    }
    #[test]
    fn single_files_in_globs() {
        let l = Libraries::read(LAKE).unwrap(); assert_eq!(l.of("F/Number/One.lean").0, "one"); assert_eq!(l.of("F/Number/One/Two.lean").0, "high"); assert_eq!(l.of("G.lean").0, "-");
        // a root that no glob names builds nothing below it
        let l = Libraries::read("[[lean_lib]]\nname = \"A\"\n[[lean_lib]]\nname = \"b\"\nroots = [\"A\"]\nglobs = [\"A.X\", \"A.Y.+\", \"A.Z.*\"]\n").unwrap();
        assert_eq!(["A.lean", "A/W.lean", "A/X.lean", "A/X/V.lean", "A/Y.lean", "A/Y/V.lean", "A/Z.lean", "A/Z/V.lean"].map(|p| l.of(p).0), ["A", "A", "b", "A", "A", "b", "b", "b"]);
    }
    #[test]
    fn the_package_and_arguments() {
        let l = Libraries::read("leanOptions = {a = 1, b = true}\nweakLeanArgs = [\"-j4\", \"-Dc=2_0\"]\n[[lean_lib]]\nname = \"A\"\nleanOptions = [{name = \"a\", value = 2}]\n").unwrap();
        assert_eq!(format!("{:?}", l.of("A/B.lean").1), "{\"a\": \"2\", \"b\": \"true\", \"c\": \"20\"}");
        assert!(Libraries::read("[[lean_lib]]\nname = \"A\"\nroots = [1]\n").is_err() && Libraries::read("[[lean_lib]]\nname = \"A\"\nleanOptions = [\"a\"]\n").is_err());
    }
}
