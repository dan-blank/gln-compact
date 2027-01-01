//! auto: improves a Lean repository with nobody in the loop. It takes finds of one kind, edits the text, compiles, takes back
//! what fails, checks, commits (in the tree's own git) and measures.
//!
//!   auto run STATE KIND [--in FOLDER] [--finds FILE] [--rounds N]     KIND: delete-unused | simp-args | drop | dedup | assume | weaken
//!   auto delete STATE [...], auto merge STATE [...]   the same with KIND `drop` (without `direct` in config.json `delete-unused`), and `dedup`
//!   auto plan STATE KIND [...]          only writes STATE/plan.tsv
//!   auto close STATE                    before a `drop` from a list: what has to join, or stays (closing.rs)
//!   auto stamp LIST FOLDER            writes LIST.sums: from what text (in FOLDER) the list was made; `drop` compares it (rows.rs)
//!   auto second TREE OUT SOURCES..  the second names (`export`, `p2m_export`, `p2m_alias`) that no word can ask for (second.rs)
//!   auto measure STATE [NAME]           full build, then one row per folder in STATE/table/
//!   auto wait STATE WAITING LIST RUN    before the run in STATE lands: what it held only for the price of compiling goes into the file WAITING (waiting.rs)
//!   auto worth STATE WAITING LIST FOLDER   what waits, in groups that share their files, and which are worth a run; each group as a file in FOLDER
//!   auto forget STATE KIND [WORD...]    takes what went back with one of these words in its message out of record.tsv (to forgotten.tsv), so that it is tried again
//!   auto why STATE...                   from STATE/record/: what was not done or taken back, by cause (cause.rs)
//!   auto state PLACE...                what every run is doing, when it ends, and what is wrong. PLACE: a state folder, the OUT folder of a builder, or a folder with */state* in it
//!   auto watch TOLD PLACE...           the same, but silent until something new is wrong; then one line for each and the end (that wakes whoever waits). TOLD: file with what was told
//!   auto trip SRC OUT LIST [--stop]    is the compile still as forecast and as the theorems assume (failures, hours, notes, text, audits)? Tells or stops at the first sign (trip.tsv)
//!                                      --calm: a failure only if the run has not cured it in 20 minutes; the cured ones as one line an hour
//!
//! `drop` works on a block of a large repository (`direct` in config.json; direct.rs): one pass, no commit. There FILE has one path
//! per line: only declarations of these files are edited, and only these files and those that import them are compiled.
//!
//! STATE is a folder with config.json (tree.rs says what is in it). Everything goes there: profiles.toml if there is one (what an
//! edit may make worse, which moves are wanted, what counts as used: the text of the tool's own profiles.toml says how), record.tsv (a row for everything taken back or kept although dearer), runs.tsv, table/, log/, and run.json, from
//! which a killed run goes on when started again. FILE: tab-separated: kind, file, name of the declaration (for simp-args: the
//! line). A round is one full build. Before each, `lake build --old` compiles only the edited files, so that their own errors
//! come out in minutes. Called as `lean`, the program is the measuring stand-in for Lean (measured.rs).
mod assume;
mod blocks;
mod calls;
mod cause;
mod closing;
mod columns;
mod cover;
mod ahead;
mod direct;
mod equal;
mod job;
mod hollow;
mod kinds;
mod listed;
mod loadorder;
mod meanings;
mod measured;
mod merge;
mod opens;
mod metrics;
mod names;
mod near;
mod outside;
mod rows;
mod second;
mod tries;
mod simp;
mod text;
mod tree;
mod trip;
mod variables;
mod waiting;
mod weaken;

use auto_general::Res;

fn main() {
    let name = std::env::args().next().unwrap_or_default();
    let end = if name.rsplit('/').next() == Some("lean") { measured::main() } else { command().map(|_| 0) };
    std::process::exit(end.unwrap_or_else(|e| {
        eprintln!("{e}");
        1
    }))
}

fn command() -> Res {
    const USAGE: &str = "auto delete|merge STATE | run|plan STATE KIND [--in FOLDER] [--finds FILE] [--rounds N] [--names | --cure]; auto close STATE; auto scopes STATE; auto stamp LIST FOLDER; auto measure STATE [NAME]; auto why STATE...; auto whole STATE... (after a power cut: is all as it was written); auto state PLACE...; auto watch TOLD PLACE... [--seconds N] [--calm]; auto forget STATE KIND [WORD...]; auto wait STATE WAITING LIST RUN; auto worth STATE WAITING LIST FOLDER; auto order OLD NEW [PACKAGE...]; auto loads TREE FILES [PACKAGE...]; auto hollow TREE; auto trip SRC OUT LIST";
    if std::env::args().nth(1).as_deref() == Some("trip") {
        return trip::command(&std::env::args().skip(2).collect::<Vec<_>>());
    }
    let mut args = std::env::args().skip(1);
    let (mut names, mut cure, mut long, mut calm) = (false, false, None, false);
    let (mut plain, mut folder, mut finds, mut limit) = (vec![], String::new(), None, 5);
    while let Some(a) = args.next() {
        let mut value = || args.next().ok_or(USAGE);
        match a.as_str() {
            "--seconds" => long = Some(value()?.parse()?),
            "--calm" => calm = true,
            "--names" => names = true,
            "--cure" => (names, cure) = (true, true),
            "--in" => folder = value()?,
            "--finds" => finds = Some(value()?),
            "--rounds" => limit = value()?.parse()?,
            _ if a.starts_with('-') && a != "-" => return Err(USAGE.into()),
            _ => plain.push(a),
        }
    }
    if let [what, states @ ..] = &plain[..] && what == "why" && !states.is_empty() {
        return cause::why(states);
    }
    if let [what, old, new, below @ ..] = &plain[..] && what == "order" {
        return loadorder::command(old, new, below);
    }
    if let [what, old, new, table, below @ ..] = &plain[..] && what == "reorder" {
        return loadorder::reorder(old, new, table, below);
    }
    if let [what, tree, files, below @ ..] = &plain[..] && what == "loads" {
        return loadorder::loads(tree, files, below);
    }
    if let [what, tree, out, below @ ..] = &plain[..] && what == "second" {
        return second::command(tree, out, below);
    }
    if let [what, tree] = &plain[..] && what == "hollow" {
        return hollow::command(tree);
    }
    if let [what, folders @ ..] = &plain[..] && what == "state" && !folders.is_empty() {
        return auto_general::watch::show(folders, &near::near);
    }
    if let [what, states @ ..] = &plain[..] && what == "suspects" && !states.is_empty() {
        return near::measure(states);
    }
    if let [what, told, folders @ ..] = &plain[..] && what == "watch" && !folders.is_empty() {
        return auto_general::watch::watch(folders, told, long.unwrap_or(auto_general::watch::LONG), calm.then(|| long.map_or((1200, 3600), |n| (n, n))), &near::near);
    }
    if let [what, list, folder] = &plain[..] && what == "stamp" {
        return rows::stamp(list, folder);
    }
    if let [what, state, path, list, last] = &plain[..] && matches!(what.as_str(), "wait" | "worth") {
        return waiting::command(what == "wait", state, path, list, last);
    }
    if let [what, states @ ..] = &plain[..] && what == "whole" && !states.is_empty() {
        let mut bad = 0;
        for s in states {
            let config: serde_json::Value = auto_general::store::read(&format!("{s}/config.json"))?;
            match auto_general::store::look(s, config["tree"].as_str().ok_or("no tree")?, true)? {
                None => println!("{s}: no written.tsv, nothing can be said"),
                Some(l) => {
                    println!("{s}: {} files, {} not as they were written{}{}", l.files, l.harm.len(), if l.open { "; a run is open" } else { "" }, if l.restarted { "; the computer was started again since" } else { "" });
                    l.harm.iter().for_each(|(n, w)| println!("  {n}: {w}"));
                    bad += l.harm.len();
                }
            }
        }
        return if bad == 0 { Ok(()) } else { Err(format!("{bad} files are not as they were written").into()) };
    }
    if let [what, state, kind, words @ ..] = &plain[..] && what == "forget" {
        let kind = kinds::Kind::parse(kind)?.name();
        if std::fs::exists(format!("{state}/run.json"))? {
            return Err("an unfinished run is there: it holds these edits as taken back".into());
        }
        let n = auto_general::record::Record(format!("{state}/record.tsv")).forget(kind, words, &format!("{state}/forgotten.tsv"))?;
        println!("{n} edits will be tried again");
        return Ok(());
    }
    let [what, state, rest @ ..] = &plain[..] else { return Err(USAGE.into()) };
    let mut tree = tree::Tree::open(state)?;
    let (what, kind) = match what.as_str() {
        "delete" => ("run", if tree.config.direct.is_some() { "drop" } else { "delete-unused" }),
        "merge" => ("run", "dedup"),
        _ => (what.as_str(), rest.first().map_or("", |k| k)),
    };
    let lock = std::fs::File::create(format!("{}/lock", tree.state))?;
    lock.try_lock().map_err(|_| "another run works in this folder")?;
    // what a run that is stopped goes on from; the texts in the tree are made anew from these
    let root = |n: &str| n.starts_with("state/before/") || ["run", "run-plan", "face", "costs", "rows"].iter().any(|r| n.strip_prefix("state/") == Some(&format!("{r}.json"))) || n == "state/written.tsv";
    if auto_general::store::begin(&tree.state, &tree.config.tree, root)? {
        // half-done tries, whose files nobody noted
        for d in ["tries", "names/new"] { let _ = std::fs::remove_dir_all(format!("{}/{d}", tree.state)); }
        if tree.config.direct.is_none() { auto_general::say("the computer was started again: Lake does not look into its own compiled files. In doubt remove .lake/build of the tree") }
    }
    let order = job::Order { kind, folder, finds, limit, names, cure };
    if matches!(what, "run" | "plan") {
        tree.profile(kind)?;
        waiting::rides(&mut tree, order.kind)?;
    }
    match what {
        "close" if tree.config.direct.is_some() => closing::close(&tree),
        "scopes" if tree.config.direct.is_some() => direct::check_scopes(&tree),
        "run" if tree.config.direct.is_some() => {
            auto_general::watch::begin(&format!("{}/run.json", tree.state));
            auto_general::watch::step("plans", "");
            direct::run(&tree, &order).inspect_err(|e| auto_general::watch::ended(&e.to_string()))
        }
        "plan" if tree.config.direct.is_some() => direct::plan(&tree, &order),
        "run" => job::run(&tree, &order),
        "plan" => {
            let (edits, left) = job::find(&tree, &blocks::Blocks::read(&tree)?, &order, &tree.profile(kind)?)?;
            let rows: String = edits.iter().map(|e| format!("{kind}\t{}\t{}\t{}{}\n", e.file, e.names.join(" "), e.lines, if e.mark.is_empty() { String::new() } else { format!("\t{}", e.mark) })).collect();
            auto_general::store::text(format!("{}/plan.tsv", tree.state), rows)?;
            println!("{} edits, {} lines; left alone: {left:?}", edits.len(), edits.iter().map(|e| e.lines).sum::<usize>());
            Ok(())
        }
        "measure" => {
            let (green, text) = tree.build(&tree.targets(), "measure.log")?;
            if !green {
                return Err(format!("the build is red: {}", tree::tail(&text)).into());
            }
            metrics::measure(&tree, &blocks::Blocks::read(&tree)?, if kind.is_empty() { "measured" } else { kind }).map(|_| ())
        }
        _ => Err(USAGE.into()),
    }
}
