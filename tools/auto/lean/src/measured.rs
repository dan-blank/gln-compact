//! Stands in for `lean` when Lake compiles a file (tree.rs puts it into a copy of the toolchain folder made of links), and
//! writes beside the compiled file X.olean what it cost, as X.cost.json. Heartbeats come from Lean's own profiler. It counts a
//! little itself, so a proof near its limit could fail because of it: a run that fails is done again without it, and only
//! that second answer counts. The compiled files are the same with and without.
use auto_general::{Res, store};
use crate::text::words;
use serde::{Deserialize, Serialize};
use std::{collections::BTreeMap, io::Write, os::unix::process::CommandExt, process::Command, time::{Instant, UNIX_EPOCH}};

#[derive(Serialize, Deserialize, Default, Clone)]
pub struct Cost {
    /// When this compilation ended, in nanoseconds: tells it from every other one, also where all else is equal.
    #[serde(default)]
    pub when: u64,
    pub cpu: f64,
    pub wall: f64,
    /// Peak memory.
    pub gb: f64,
    pub ok: bool,
    /// Declaration -> heartbeats in the unit of `maxHeartbeats` (1,000 raw ones). None: not known.
    pub hb: Option<BTreeMap<String, u64>>,
}

/// Raw heartbeats: smaller steps are left out.
const FLOOR: u64 = 1_000_000;

#[derive(Deserialize)]
struct Profile {
    threads: Vec<Thread>,
}
#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct Thread {
    stack_table: Stacks,
    string_array: Vec<String>,
    func_table: Names,
    frame_table: Frames,
    samples: Samples,
}
#[derive(Deserialize)]
struct Stacks {
    frame: Vec<usize>,
    prefix: Vec<Option<usize>>,
}
#[derive(Deserialize)]
struct Names {
    name: Vec<usize>,
}
#[derive(Deserialize)]
struct Frames {
    func: Vec<usize>,
}
#[derive(Deserialize)]
struct Samples {
    stack: Vec<usize>,
    weight: Vec<f64>,
}

/// The declaration that a step at the top of the profile belongs to.
fn label(text: &str) -> String {
    if let Some(r) = text.strip_prefix("Elab.async: ") {
        let name = r.strip_prefix("elaborating proof of ").or_else(|| r.split_once(" of ").filter(|x| !x.0.contains(':')).map(|x| x.1));
        if let Some(n) = name.and_then(|n| n.split_whitespace().next()) {
            return n.into();
        }
    }
    let code = crate::text::blank(text);
    for (i, w) in words(&code) {
        if matches!(w, "theorem" | "lemma" | "def" | "abbrev" | "instance" | "structure" | "class" | "inductive") {
            let rest = &code[i + w.len()..];
            let name = rest.trim_start().split(|c: char| c.is_whitespace() || ":({[".contains(c)).next().unwrap_or("");
            if rest.starts_with(char::is_whitespace) && !name.is_empty() {
                return name.into();
            }
        }
    }
    "(other)".into()
}

fn heartbeats(path: &str) -> Res<BTreeMap<String, u64>> {
    let mut sum = BTreeMap::<String, f64>::new();
    for t in store::read::<Profile>(path)?.threads {
        let mut root: Vec<Option<String>> = vec![];
        for (s, up) in t.stack_table.prefix.iter().enumerate() {
            // a parent comes before its children
            let name = &t.string_array[t.func_table.name[t.frame_table.func[t.stack_table.frame[s]]]];
            let above = up.and_then(|u| root[u].clone());
            root.push(if name.starts_with("runFrontend") { None } else { above.or_else(|| Some(label(name))) });
        }
        for (s, w) in t.samples.stack.iter().zip(&t.samples.weight) {
            if let (true, Some(r)) = (*w != 0., &root[*s]) {
                *sum.entry(r.clone()).or_default() += w / 1e6;
            }
        }
    }
    for short in sum.keys().cloned().collect::<Vec<_>>() {
        // statement and proof are two entries: join them
        let whole: Vec<_> = sum.keys().filter(|k| **k != short && crate::text::ends(k, &short)).cloned().collect();
        if let [w] = &whole[..] {
            let v = sum.remove(&short).unwrap_or(0.);
            *sum.entry(w.clone()).or_default() += v;
        }
    }
    Ok(sum.into_iter().map(|(k, v)| (k, v.round() as u64)).collect())
}

/// Processor seconds and peak memory (GB) of all finished children; Linux with 64 bits.
fn used() -> (f64, f64) {
    unsafe extern "C" {
        fn getrusage(who: i32, usage: *mut [i64; 18]) -> i32;
    }
    let mut u = [0; 18]; // user s, µs; system s, µs; peak kB; 13 more
    unsafe { getrusage(-1, &mut u) };
    ((u[0] + u[2]) as f64 + (u[1] + u[3]) as f64 / 1e6, u[4] as f64 / 1048576.)
}

pub fn main() -> Res<i32> {
    let lean = std::env::var("AUTO_LEAN")?;
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    let out = args.iter().position(|a| a == "-o").and_then(|i| args.get(i + 1)).and_then(|a| a.to_str());
    let Some(base) = out.filter(|_| args.iter().any(|a| a == "--setup")).map(|o| o.trim_end_matches(".olean")) else {
        return Err(Command::new(lean).args(args).exec().into());
    };
    let (start, profile) = (Instant::now(), format!("{base}.profile.json"));
    let mut run = Command::new(&lean)
        .args(["-Dtrace.profiler=true", "-Dtrace.profiler.useHeartbeats=true", "-Dtrace.profiler.output.pp=true"])
        .args([format!("-Dtrace.profiler.threshold={FLOOR}"), format!("-Dtrace.profiler.output={profile}")])
        .args(&args)
        .output()?;
    let hb = if run.status.success() { heartbeats(&profile).ok() } else { None };
    if !run.status.success() {
        run = Command::new(&lean).args(&args).output()?;
    }
    let _ = std::fs::remove_file(&profile);
    let round = |x: f64| (x * 100.).round() / 100.;
    let (cpu, gb) = used();
    let when = UNIX_EPOCH.elapsed()?.as_nanos() as u64;
    let cost = Cost { when, cpu: round(cpu), wall: round(start.elapsed().as_secs_f64()), gb: round(gb), ok: run.status.success(), hb };
    store::write(&format!("{base}.cost.json"), &cost)?;
    std::io::stdout().write_all(&run.stdout)?;
    std::io::stderr().write_all(&run.stderr)?;
    Ok(run.status.code().unwrap_or(1))
}
