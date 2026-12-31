//! Reads what `lean4export` wrote about a checked proof, and compares it with the source text it came from.
mod bound;
mod classes;
mod compare;
mod conv;
mod covers;
mod edits;
mod equal;
mod facts;
mod git;
mod gone;
mod hold;
mod idle;
mod join;
mod lakefile;
mod line;
mod meant;
mod options;
mod order;
mod pack;
mod pairs;
mod plan;
mod positions;
mod random;
mod reasons;
mod scopes;
mod sight;
mod source;
mod stream;
mod stretch;
mod term;
mod text;
mod held;
mod words;

use std::path::Path;

type Res<T = ()> = Result<T, Box<dyn std::error::Error>>;

const USAGE: &str = "usage: export COMMAND
  pack EXPORT.zst DIR [--head]    the export as compact tables in DIR (8 bytes a term); --head: the file may break off
  cut DIR OUT                     the same tables with statements and definitions only, no proofs: all that `covers` needs
  covers DIR GRAPH DECLARATIONS.tsv PAIRS.tsv OUT.tsv
                                  for each row \"A, B, file of A, file of B\": can A stand wherever B is used? yes, no or open, the reason, and who uses B;
                                  OUT.positions: where each statement asks for an odd prime or names a definition that changes
  facts DIR OUT [THREADS]         OUT/facts.tsv: kind, name, hashes, sizes, idle hypotheses of every constant; OUT/cited: who cites whom
  equal DIR GRAPH REPO REV OUT    OUT/numbers.tsv: for every constant the first one that is the same; GRAPH: where `facts` put `cited`; REV: the text of the export
  classes REPO REV NUMBERS.tsv GRAPH DECLARATIONS.tsv OUT   OUT/{members,classes,order}.tsv for the text at REV
  source REPO REV PREFIX          the declarations found in the text of the files under PREFIX
  compare REPO REV FACTS.tsv BLOCKS.tsv OUT TABLE.tsv
                                  OUT/{declarations,files,unused,equal,library}.tsv, and TABLE.tsv with a row per block
  stretch REPO REV NUMBERS.tsv GRAPH DECLARATIONS.tsv OUT [--first=SET ..] [--edits [--ilean=DIR]] [SET ..]
                                  what goes, stays, is written and compiled when a set of files goes and its users cite equals; SET: a folder, a file or @LIST;
                                  without SET the whole source is searched: OUT/list.tsv, and tables per set;
                                  --edits: OUT/edits.json, the finished edits for `auto`; DIR: MODULE.ilean files, Lean's own places of the declarations
  options REPO BEFORE AFTER OUT.tsv
                                  does every command still see the option values it saw, those of its library included? AFTER: a revision, or a folder with the
                                  files that change; one row per option that differs, and exit 1. For every list of edits before it lands
  options of LAKEFILE LIST        the library and the options that each file of LIST gets
  idle REPO REV OUT               command lines without effect (options that say what holds, linters, empty sections): OUT/rows.tsv, and the new text in OUT/src
  idle state ROOT LIST            what holds before every command, to compare with Lean's own scopes
  sight REPO REV EDITS.json LIBRARY.tsv FACTS.tsv|- OUT [SET ..]
                                  what the edits change for the files above that are not edited, per set and for all together: OUT/{sets,above}.tsv, OUT/new.txt;
                                  first with `-`: new.txt lists the modules whose facts are needed; LIBRARY, FACTS: sight/Facts.lean
  hold REPO REV DECLARATIONS.tsv LIBRARY.tsv WANT OUT [PLAN.tsv]
                                  WANT: folders, files or FILE<tab>NAME that may go. OUT/{only,held,needs}.tsv; with PLAN (FILE<tab>NAME that go):
                                  OUT/check.tsv, what stays and needs one that goes. Nothing is compiled
  plan DIR GRAPH OUT [EARLIER.tsv ..] PLAN.tsv
                                  a finished plan against the terms, by the rule proved in proof/: OUT gets a line per refused row, OUT.edges the new needs of files;
                                  GRAPH also has declarations.tsv; FROZEN=comparator.json, IMPORTS=imports.tsv switch on those tests
  order terms GRAPH DECLARATIONS.tsv FROZEN.json WORK [QUESTION ..]
                                  one proved order of all that the main theorems need; QUESTION: \"what NAME\", \"who NAME\", \"lines NAME ..\"; CHECKER=the program of proof/order;
                                  \"circle X Y\": would X, written as Y from now on, make a circle?
  order unused DUMP DECLARATIONS.tsv OUT
                                  DUMP: the tables of `hold`. OUT/only.tsv what can go, OUT/needs.tsv what comes back with each one, both for `auto`; OUT/groups.tsv
  order files ROOT WORK [--new=PAIRS.tsv] [QUESTION ..]
                                  no circle of imports in the tree, nor with the new ones (FILE<tab>FILE TO IMPORT), each alone and all together
  order held DUMP DECLARATIONS.tsv REPO REVISION WORK   a reason for every held declaration, judged by the proved checker (HELD=proof/order/build/held)
  order words DUMP DECLARATIONS.tsv WORK   the words that hold unused declarations, by the lines behind them
  join DUMP OUT.tsv [LIST ..] [--away=FILES] [--text=DIR [--new=DIR [--opens=PROGRAM]] --edit=NAME=DIR ..]
                                  lists of things that go (FILE<tab>NAME or `line N`) and edits, before they become one text: what stays and asks for what goes,
                                  lines written in two ways, how many cases judged; DUMP: the tables of `hold`; exit 0 yes, 1 a fault, 3 some case not judged
  mark takes|relies LIST DIR [CHECK]   LIST.kind: whether the list only takes, or rests on a stand-in (CHECK judges it on the joined text), and the sum of its text
  random SEED FIRST COUNT DIR     random small cases for `plan` and for the Lean rule (proof/Run.lean)
  judge DIR..                     compares the answers of the two on the cases in DIRs";

fn main() -> Res {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.iter().map(String::as_str).collect::<Vec<_>>()[..] {
        ["pack", zst, dir] => pack::pack(zst, Path::new(dir), false),
        ["pack", zst, dir, "--head"] => pack::pack(zst, Path::new(dir), true),
        ["cut", dir, out] => pack::cut(Path::new(dir), Path::new(out)),
        ["covers", dir, graph, files, pairs, out] => pairs::pairs(Path::new(dir), Path::new(graph), Path::new(files), Path::new(pairs), Path::new(out)),
        ["facts", dir, out] => facts::facts(Path::new(dir), Path::new(out), 5),
        ["facts", dir, out, threads] => facts::facts(Path::new(dir), Path::new(out), threads.parse()?),
        ["equal", dir, graph, repo, revision, out] => equal::equal(Path::new(dir), Path::new(graph), &compare::sources(repo, revision)?, Path::new(out)),
        ["classes", repo, revision, numbers, graph, statuses, out] => classes::classes(compare::sources(repo, revision)?, Path::new(numbers), Path::new(graph), Path::new(statuses), Path::new(out)),
        ["source", repo, revision, prefix] => compare::dump(repo, revision, prefix),
        ["stretch", repo, revision, numbers, graph, statuses, out, ref sets @ ..] => stretch::stretch(repo, revision, numbers, graph, statuses, out, sets),
        ["ranges", tree, ileans, out] => edits::check(tree, ileans, out),
        ["compare", repo, revision, facts, blocks, out, table] => compare::compare(repo, revision, Path::new(facts), blocks, Path::new(out), Path::new(table)),
        ["sight", repo, revision, list, library, facts, out, ref chosen @ ..] => sight::sight(repo, revision, list, library, (facts != "-").then_some(facts), out, chosen),
        ["hold", repo, revision, list, library, want, out] => hold::hold(repo, revision, list, library, want, Path::new(out), None),
        ["hold", repo, revision, list, library, want, out, plan] => hold::hold(repo, revision, list, library, want, Path::new(out), Some(plan)),
        ["plan", dir, graph, out, ref base @ .., last] => plan::plan(Path::new(dir), Path::new(graph), base, last, out),
        ["options", "of", lakefile, list] => options::of(lakefile, list),
        ["options", repo, before, after, out] => options::options(repo, before, after, out),
        ["idle", "state", root, list] => idle::state(root, list),
        ["idle", repo, revision, out] => idle::command(repo, revision, out),
        ["mark", kind, list, text] => join::mark(kind, list, text, None),
        ["mark", kind, list, text, check] => join::mark(kind, list, text, Some(check)),
        ["join", dump, out, ref more @ ..] => join::join(dump, out, more),
        ["order", "terms", graph, list, frozen, work, ref ask @ ..] => order::order_terms(graph, list, frozen, Path::new(work), ask),
        ["order", "unused", dump, list, out] => gone::unused(dump, list, Path::new(out)),
        ["order", "files", root, work, ref ask @ ..] => match ask { [n, ask @ ..] if n.starts_with("--new=") => gone::files(root, Path::new(work), Some(&n[6..]), ask), _ => gone::files(root, Path::new(work), None, ask) },
        ["order", "held", dump, list, repo, rev, work] => held::held(dump, list, repo, rev, Path::new(work)),
        ["order", "words", dump, list, work, ref ask @ ..] => words::order_words(dump, list, Path::new(work), ask),
        ["random", seed, first, count, dir] => random::random(seed.parse()?, first.parse()?, count.parse()?, Path::new(dir)),
        ["judge", ref dirs @ ..] => random::judge(dirs),
        _ => Err(USAGE.into()),
    }
}
