//! The Lean repository under work: its files, Lake runs, and what the compiled files say (kept under Lake's own hash).
use crate::measured::Cost;
use auto_general::{Res, store, store::Store};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::{
    collections::{BTreeMap, BTreeSet, HashMap},
    fs,
    os::unix::fs::symlink,
    process::Command,
};

/// STATE/config.json.
#[derive(Deserialize)]
pub struct Config {
    /// The folder of the repository, and that of the sources in it.
    pub tree: String,
    pub src: String,
    /// First parts of the module names, and what Lake is asked to build (by default the same).
    pub libs: Vec<String>,
    #[serde(default)]
    pub targets: Vec<String>,
    /// Modules whose declarations are never touched.
    #[serde(default)]
    pub protect: Vec<String>,
    /// What an edit may make worse: the name of a profile in profiles.toml.
    pub profile: Option<String>,
    /// A Lean file that prints the axioms of the main statements.
    pub axioms: Option<String>,
    /// Words put before `lake`.
    #[serde(default)]
    pub lake: Vec<String>,
    /// For traps.sh only: declarations taken for unused whatever is known about them.
    #[serde(default)]
    pub force: Vec<String>,
    /// Not Lake, but a program that calls `lean` file by file.
    pub direct: Option<Direct>,
}

/// A block of files in a copy of a large repository (gln): its own compile program, no git, no costs.
#[derive(Deserialize)]
pub struct Direct {
    /// build.py (tool/builder), and the folder it writes to.
    pub builder: String,
    pub out: String,
    /// Called for the facts, in the same kind of sandbox.
    pub lean: String,
    /// Folders with the compiled files of other packages.
    #[serde(default)]
    pub packages: Vec<String>,
    /// Only declarations below this folder are edited.
    pub block: String,
    /// File with one path per line: these files go whole as soon as they declare nothing, whatever other commands are left in them.
    #[serde(default)]
    pub away: Option<String>,
    /// The whole repository: who else names something of the block, and its file of frozen statements.
    pub whole: String,
    pub frozen: Option<String>,
    #[serde(default = "four")]
    pub jobs: usize,
    /// `drop` takes its finds from this table (listed.rs), those with one of these statuses.
    pub list: Option<String>,
    #[serde(default)]
    pub statuses: Vec<String>,
    /// "go on": rows of a table that do not fit the text do not stop the run (rows.rs).
    #[serde(default)]
    pub unfit: Option<String>,
    /// `dedup` takes the equal declarations from this table instead of Same.lean (equal.rs), and may go across folders:
    /// `folders` below `block`, if any are named, are those whose declarations are edited.
    pub equal: Option<String>,
    #[serde(default)]
    pub folders: Vec<String>,
    /// Instead of `equal`, in a run of its own after that one: theorems that are equal but for the order of their inputs (`order.tsv` of tool/export).
    /// The callers cite the one that stays with its inputs in its order, or the proof becomes one line (cover.rs).
    pub order: Option<String>,
    /// ... and only what this file names: see `Only` in closing.rs.
    pub only: Option<String>,
    /// `dedup`: one name a line, declarations that are not merged away, for example since the import that this brings is seen by too many files above
    /// (`export sight`). They may still be the ones that stay.
    #[serde(default)]
    pub leave: Option<String>,
    /// `needs.tsv` of `export hold`: FILE, NAME, FILE, NAME. `only` is then its `only.tsv`, a plan that is whole: nothing more is held by a word, and
    /// an edit that is taken back brings back what this file says.
    #[serde(default)]
    pub needs: Option<String>,
    /// The list of changes that wait for a file to be compiled again (waiting.rs).
    pub waiting: Option<String>,
    /// Files outside the block whose declarations may change too: what waits there has all its files in this tree. `rides` in waiting.rs fills it.
    #[serde(skip)]
    pub also: BTreeSet<String>,
}

impl Direct {
    /// The lines of `away`.
    pub fn away(&self) -> auto_general::Res<std::collections::HashSet<String>> {
        Ok(self.away.as_ref().map_or(Ok(String::new()), std::fs::read_to_string)?.lines().map(String::from).collect())
    }

    pub fn here(&self, file: &str) -> bool {
        self.within(file) || self.also.contains(file)
    }

    pub fn within(&self, file: &str) -> bool {
        file.starts_with(&self.block) && (self.folders.is_empty() || self.folders.iter().any(|f| file.strip_prefix(f.trim_end_matches('/')).is_some_and(|r| r.is_empty() || r.starts_with('/'))))
    }
}

fn four() -> usize {
    4
}

/// A name that Lean resolved, and where it stands (first and last line and column): lines from 0, columns in UTF-16.
pub struct Reference {
    pub module: String,
    pub name: String,
    pub usages: Vec<[usize; 4]>,
}

/// A constant of a compiled file; see Facts.lean.
#[derive(Serialize, Deserialize, Clone)]
pub struct Fact {
    #[serde(default, skip_serializing)]
    pub m: String,
    pub n: String,
    pub k: String,
    pub r: Option<[usize; 4]>,
    pub t: String,
    pub v: String,
    pub s: u64,
    pub p: u64,
    pub u: Vec<String>,
    /// Names of the arguments, with `{`, `⦃` or `[` behind those that are not explicit; names of the universes.
    #[serde(default)]
    pub b: Vec<String>,
    #[serde(default)]
    pub l: Vec<String>,
    pub i: bool,
    pub d: bool,
    pub x: bool,
    /// What it says without the proofs in it, then each assumption; the constants of the project in that; it is a notation.
    #[serde(default)]
    pub c: Vec<String>,
    #[serde(default)]
    pub w: Vec<String>,
    #[serde(default)]
    pub y: bool,
}

pub struct Tree {
    pub state: String,
    pub config: Config,
    /// Where the compiled files are.
    pub lib: String,
    env: Vec<(&'static str, String)>,
}

const FACTS: &str = include_str!("../../Facts.lean");
const SAME: &str = include_str!("../../Same.lean");

fn short_hash(text: &str) -> String {
    format!("{:x}", text.bytes().fold(0xcbf29ce484222325u64, |h, b| (h ^ b as u64).wrapping_mul(0x100000001b3)))
}

/// Which program wrote the facts: part of the key under which they are kept.
pub fn facts_program() -> String {
    short_hash(FACTS)
}

/// Declarations of the same group are the same, for Lean as it is and once equal structures are made one (see Same.lean).
/// A name without a row is alone.
pub struct Group {
    pub first: String,
    pub planned: String,
    /// Of a table: 0 for the one that should stay, 1 for one that could, 2 for the others; what became equal below for this to hold.
    pub rank: u8,
    pub through: Vec<(String, String)>,
}

impl Tree {
    /// The profile that config.json names, if it wants this kind of edit.
    pub fn profile(&self, kind: &str) -> Res<auto_general::settings::Settings> {
        let profile = auto_general::settings::Settings::read(&self.state, self.config.profile.as_deref())?;
        profile.wants(crate::kinds::Kind::parse(kind)?.a_move()).map(|_| profile)
    }

    pub fn open(state: &str) -> Res<Tree> {
        let state = fs::canonicalize(state)?.to_str().ok_or("the path is not UTF-8")?.to_string();
        let mut config: Config = store::read(&format!("{state}/config.json"))?;
        if config.targets.is_empty() {
            config.targets = config.libs.clone();
        }
        for d in ["log", "facts", "table", "toolchain/bin"] {
            fs::create_dir_all(format!("{state}/{d}"))?;
        }
        if let Some(d) = &config.direct {
            return Ok(Tree { lib: format!("{}/lib", d.out), state, config, env: vec![] });
        }
        let real = Command::new("lean").arg("--print-prefix").current_dir(&config.tree).output()?;
        let real = String::from_utf8(real.stdout)?.trim().to_string();
        // Links to the real toolchain, but `lean` is this program.
        let fake = format!("{state}/toolchain");
        for sub in ["", "bin/"] {
            for f in fs::read_dir(format!("{real}/{sub}"))? {
                let name = format!("{sub}{}", f?.file_name().to_string_lossy());
                if name != "bin" && name != "bin/lean" {
                    link(&format!("{real}/{name}"), &format!("{fake}/{name}"))?;
                }
            }
        }
        link(std::env::current_exe()?.to_str().ok_or("the path is not UTF-8")?, &format!("{fake}/bin/lean"))?;
        let env = vec![
            ("AUTO_LEAN", format!("{real}/bin/lean")),
            ("LAKE_OVERRIDE_LEAN", "true".into()),
            ("LEAN_SYSROOT", fake),
            ("LAKE_ARTIFACT_CACHE", "false".into()),
        ];
        Ok(Tree { lib: format!("{}/.lake/build/lib/lean", config.tree), state, config, env })
    }

    /// Module -> path below the tree.
    pub fn modules(&self) -> BTreeMap<String, String> {
        self.modules_in(&self.config.tree)
    }

    pub fn imports_of(&self, path: &str) -> Res<Vec<String>> {
        Ok(crate::listed::imports(&self.read(path)?))
    }

    /// The same in a copy of the tree.
    pub fn modules_in(&self, tree: &str) -> BTreeMap<String, String> {
        fn walk(top: &str, at: String, out: &mut Vec<String>) {
            for f in fs::read_dir(format!("{top}/{at}")).into_iter().flatten().map(|f| f.unwrap_or_else(|e| panic!("{top}/{at}: {e}"))) {
                let path = format!("{at}/{}", f.file_name().to_string_lossy());
                if f.path().is_dir() { walk(top, path, out) } else { out.push(path) }
            }
        }
        let (src, mut files) = (self.config.src.trim_end_matches('/'), vec![]);
        let top = format!("{tree}/{src}");
        for lib in &self.config.libs {
            if fs::exists(format!("{top}/{lib}.lean")).unwrap_or(false) {
                files.push(format!("{lib}.lean"));
            }
            walk(&top, lib.clone(), &mut files);
        }
        let below = if src == "." { String::new() } else { format!("{src}/") };
        files.iter().filter_map(|f| Some((f.strip_suffix(".lean")?.replace('/', "."), format!("{below}{f}")))).collect()
    }

    pub fn full(&self, path: &str) -> String {
        format!("{}/{path}", self.config.tree)
    }

    pub fn read(&self, path: &str) -> Res<String> {
        fs::read_to_string(self.full(path)).map_err(|e| format!("{path}: {e}").into())
    }

    pub fn git(&self, args: &[&str]) -> Res<String> {
        let out = Command::new("git").args(["-c", "core.fsync=all", "-C"]).arg(&self.config.tree).args(args).output()?;
        if !out.status.success() {
            return Err(format!("git {args:?}: {}", String::from_utf8_lossy(&out.stderr)).into());
        }
        Ok(String::from_utf8(out.stdout)?)
    }

    /// Runs `lake ARGS`, the output also in STATE/log/LOG: (success, output).
    pub fn lake(&self, args: &[&str], log: &str, env: &[(&str, String)]) -> Res<(bool, String)> {
        let words: Vec<&str> = self.config.lake.iter().map(String::as_str).chain(["lake"]).chain(args.iter().copied()).collect();
        let path = format!("{}/log/{log}", self.state);
        let file = fs::File::create(&path)?;
        let ok = Command::new(words[0])
            .args(&words[1..])
            .current_dir(&self.config.tree)
            .envs(env.iter().map(|(k, v)| (k, v)))
            .stdin(std::process::Stdio::null())
            .stdout(file.try_clone()?)
            .stderr(file)
            .status()?
            .success();
        Ok((ok, String::from_utf8_lossy(&fs::read(path)?).into_owned()))
    }

    /// `lake build ARGS` with the costs written beside the compiled files.
    pub fn build(&self, args: &[&str], log: &str) -> Res<(bool, String)> {
        self.lake(&[&["build"], args].concat(), log, &self.env)
    }

    pub fn targets(&self) -> Vec<&str> {
        self.config.targets.iter().map(String::as_str).collect()
    }

    /// Module -> the modules of the project it imports.
    pub fn imports(&self) -> Res<BTreeMap<String, Vec<String>>> {
        let ours = self.modules();
        ours.iter().map(|(m, p)| Ok((m.clone(), self.imports_of(p)?.into_iter().filter(|m| ours.contains_key(m)).collect()))).collect()
    }

    /// The files that `file` imports, directly or not.
    pub fn above(&self, file: &str) -> Res<BTreeSet<String>> {
        let (imports, modules) = (self.imports()?, self.modules());
        let mut todo: Vec<&String> = modules.iter().filter(|x| x.1 == file).map(|x| x.0).collect();
        let mut seen = BTreeSet::new();
        while let Some(m) = todo.pop() {
            todo.extend(imports[m].iter().filter(|i| seen.insert(modules[*i].clone())));
        }
        Ok(seen)
    }

    fn beside(&self, module: &str, end: &str) -> String {
        format!("{}/{}.{end}", self.lib, module.replace('.', "/"))
    }

    /// What the .ilean file says, in both forms that Lean has written it in.
    pub fn references(&self, module: &str) -> Res<Vec<Reference>> {
        let path = self.config.direct.as_ref().map_or_else(|| self.beside(module, "ilean"), |d| format!("{}/ilean/{module}.ilean", d.out));
        let file: Value = store::read(&path).map_err(|e| format!("{path}: {e}"))?;
        let one = |module: &Value, name: &Value, info: &Value| {
            let n = |u: &Value, i: usize| u[i].as_u64().unwrap_or(0) as usize;
            let usages = info["usages"].as_array().into_iter().flatten().map(|u| [n(u, 0), n(u, 1), n(u, 2), n(u, 3)]).collect();
            Some(Reference { module: module.as_str()?.into(), name: name.as_str()?.into(), usages })
        };
        match &file["references"] {
            Value::Array(all) => Ok(all.chunks(2).filter(|p| p.len() == 2 && p[0][0] == 0).filter_map(|p| one(&p[0][1], &p[0][2], &p[1])).collect()),
            Value::Object(all) => {
                let keys = all.iter().map(|(k, info)| Ok((serde_json::from_str::<Value>(k)?, info)));
                Ok(keys.collect::<Res<Vec<_>>>()?.iter().filter_map(|(k, info)| one(&k["c"]["m"], &k["c"]["n"], info)).collect())
            }
            _ => Err(format!("{path}: no `references`").into()),
        }
    }

    pub fn cost(&self, module: &str) -> Cost {
        store::read(&self.beside(module, "cost.json")).unwrap_or_default()
    }

    /// Lake's hash of everything the compiled file depends on, and the messages of the compilation: (level, text).
    pub fn trace(&self, module: &str) -> (Option<String>, Vec<(String, String)>) {
        if let Some(d) = &self.config.direct {
            let key = fs::read(format!("{}/log/{module}.key", d.out)).ok();
            return (key.map(|k| k.iter().map(|b| format!("{b:02x}")).collect()), vec![]);
        }
        let t: Value = store::read(&self.beside(module, "trace")).unwrap_or_default();
        let text = |v: &Value| v.as_str().unwrap_or("").to_string();
        let log = t["log"].as_array().into_iter().flatten().map(|w| (text(&w["level"]), text(&w["message"]))).collect();
        (t["depHash"].as_str().map(String::from), log)
    }

    /// Bytes of the compiled files.
    pub fn compiled(&self, module: &str) -> u64 {
        ["olean", "olean.server", "olean.private"].iter().filter_map(|e| fs::metadata(self.beside(module, e)).ok()).map(|m| m.len()).sum()
    }

    /// Module -> its constants. Read again only where Lake's hash has changed.
    pub fn facts(&self) -> Res<BTreeMap<String, Vec<Fact>>> {
        let (kept, modules) = (Store(format!("{}/facts", self.state)), self.modules());
        let program = facts_program();
        let (mut out, mut stale) = (BTreeMap::new(), vec![]);
        for m in modules.keys() {
            // facts that an older program wrote are read again
            let hash = self.trace(m).0.map_or(String::new(), |h| format!("{h} {program}"));
            match kept.get(m, &hash).filter(|_| !hash.is_empty()) {
                Some(f) => _ = out.insert(m.clone(), f),
                None => stale.push((m, hash)),
            }
        }
        if !stale.is_empty() {
            let at = |f: &str| format!("{}/{f}", self.state);
            auto_general::store::rough(at("facts.in"), stale.iter().map(|x| x.0.as_str()).collect::<Vec<_>>().join("\n"))?;
            self.ask(FACTS, &[("FACTS_IN", at("facts.in")), ("FACTS_OUT", at("facts.out"))])?;
            let mut new = HashMap::<String, Vec<Fact>>::new();
            for line in fs::read_to_string(at("facts.out"))?.lines() {
                let f: Fact = serde_json::from_str(line)?;
                new.entry(f.m.clone()).or_default().push(f);
            }
            fs::remove_file(at("facts.out"))?;
            for (m, hash) in stale {
                let f = new.remove(m).unwrap_or_default();
                kept.put(m, &hash, &f)?;
                out.insert(m.clone(), f);
            }
        }
        Ok(out)
    }

    /// Runs a Lean program with all modules imported.
    fn ask(&self, program: &str, env: &[(&str, String)]) -> Res {
        let file = format!("{}/Run.lean", self.state);
        let modules = self.modules();
        auto_general::store::rough(&file, "import Lean\n".repeat(self.config.direct.is_some() as usize) + &modules.keys().map(|m| format!("import {m}\n")).collect::<String>() + program)?;
        let env = [env, &[("FACTS_ROOTS", self.config.libs.join(","))]].concat();
        let (ok, text) = match &self.config.direct {
            Some(d) => self.sandboxed(d, &file, &env)?,
            None => self.lake(&["env", "lean", &file], "facts.log", &env)?,
        };
        if ok { Ok(()) } else { Err(format!("reading the compiled files failed: {}", tail(&text)).into()) }
    }

    /// Name -> its group. Read again only when some compiled file has changed.
    pub fn same(&self) -> Res<HashMap<String, Group>> {
        let (path, out) = (format!("{}/same.tsv", self.state), format!("{}/same.out", self.state));
        let now: String = self.modules().keys().map(|m| format!("{m} {} ", self.trace(m).0.unwrap_or_default())).collect();
        let now = short_hash(&now) + "\n";
        let kept = fs::read_to_string(&path).ok().filter(|t| t.starts_with(&now));
        let text = match kept {
            Some(text) => text,
            None => {
                self.ask(SAME, &[("SAME_OUT", out.clone())])?;
                let text = now + &fs::read_to_string(&out)?;
                auto_general::store::text(&path, text.as_str())?;
                fs::remove_file(&out)?;
                text
            }
        };
        let row = |l: &str| {
            let mut w = l.split('\t').map(String::from);
            Some((w.next()?, Group { first: w.next()?, planned: w.next()?, rank: 0, through: vec![] }))
        };
        Ok(text.lines().skip(1).filter_map(row).collect())
    }

    /// Runs `lean FILE` on the compiled files without network; it can write only into STATE.
    pub fn sandboxed(&self, d: &Direct, file: &str, env: &[(&str, String)]) -> Res<(bool, String)> {
        let path: Vec<&str> = std::iter::once(self.lib.as_str()).chain(d.packages.iter().map(String::as_str)).collect();
        let mut c = Command::new("bwrap");
        c.args(["--unshare-net", "--unshare-pid", "--die-with-parent", "--ro-bind", "/", "/", "--dev", "/dev", "--proc", "/proc"]);
        c.args(auto_general::hide()).args(["--bind", &self.state, &self.state, "--chdir", "/", "--setenv", "LEAN_PATH", &path.join(":")]);
        env.iter().for_each(|(k, v)| _ = c.args(["--setenv", k, v]));
        let out = c.args(["nice", "-n", "19", &d.lean, file]).output().map_err(|e| format!("bwrap: {e}"))?;
        Ok((out.status.success(), format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr))))
    }

    pub fn axioms(&self) -> Res<Vec<String>> {
        let Some(file) = &self.config.axioms else { return Ok(vec![]) };
        let (ok, text) = self.lake(&["env", "lean", file], "axioms.log", &[])?;
        if ok { Ok(text.lines().map(String::from).collect()) } else { Err(format!("{file} fails: {}", tail(&text)).into()) }
    }
}

/// The last 600 characters.
pub fn tail(text: &str) -> String {
    let n = text.chars().count();
    text.chars().skip(n.saturating_sub(600)).collect()
}

fn link(to: &str, at: &str) -> Res {
    if fs::read_link(at).is_ok_and(|t| t.to_str() == Some(to)) {
        return Ok(());
    }
    let _ = fs::remove_file(at);
    Ok(symlink(to, at)?)
}
