# Tools: unused and repeated declarations out of a Lean project
For large Lean projects: finds declarations that nothing uses or that stand there twice, takes them out, compiles, and produces a patch. A research tool, made with LLM help. x86-64 Linux, Lean 4.34.1. Licence: Apache 2.0; what comes from others is in [`NOTICE`](NOTICE).

## Try it
Needs `lean` and `lake` (from `elan`), `cargo`, `python3`, `git`, `bwrap`, `setpriv`; `nix develop` brings all of them, Lean 4.34.1 pinned by its SHA-256. Here, in `tools/`:
```
cp -r example /tmp/demo && (cd /tmp/demo && lake build)
python3 tidy.py setup /tmp/demo /tmp/work --keep Demo/Main.lean
python3 tidy.py list /tmp/work
python3 tidy.py delete /tmp/work
python3 tidy.py merge /tmp/work
python3 tidy.py why /tmp/work
python3 tidy.py diff /tmp/work > /tmp/demo.patch
```
`delete` takes out 3 declarations and puts `by_name` back: only the compile sees that it is used. `merge` takes out `twice` and `twice_eq`, which repeat `double` and `double_eq`, and changes their users. Your project is only read. Apply the patch, then run `lake build` yourself.

`--keep` names a file with your main results. What it declares stays, and so does every name that its text mentions, also a copy that could be merged; `why` then says "its name occurs in files outside".

## How it works
- `auto` edits by fixed rules, compiles, puts back what fails and records the cause.
- `builder/build.py` compiles file by file, without network, and keeps what did not change. With Mathlib, `builder/make.sh` makes a program that loads Mathlib once for many files; it needs up to 12 GB. It also makes `asked.so`, for the notes of asked names (`ASKED=1`).
- How far is a compile? `builder/progress.sh OUT` says it from outside (OUT: the folder of the run): share done, time left, failed files, memory, disk; the last line is OK, ENDED, LOOK or ALARM.
- `export` reads the proof terms that [`lean4export`](https://github.com/leanprover/lean4export) writes: what does no proof use, what is there twice?
- `lean/` is no tool but a faster Lean for work in between: [what it changes, by whom, and why its results do not count by themselves](lean/README.md#faster-compiles-with-a-patched-lean).
- `checks OLD NEW LIST OUT` compares the text before and after a deletion: imports, names that are gone but still used, load order, new parse errors, changed statements. A check that read nothing counts as failed. `checks pick` chooses the files for a compile test.
- `export order` puts all declarations in one order: what falls with X stands right behind X.

## What is proved
`./proofs.sh` checks all of it in about 2 minutes. Every proof is about a small model; none is about the text edits.
- `export/proof`: when a plan of deletions and merges is safe, in a small model of Lean. It does not cover universes or inductive types. The rule is compared with the program on random cases.
- `export/proof/order`: if the checker says yes to a finished order, what falls with a declaration is the stretch behind it. Assumed: the table of who needs whom is right.
- `auto/rows`: if the checker says yes, every row of a list has exactly one fate. Assumed: nothing about how the edits were made.
- `auto/LoadOrder.lean`: in which order Lean loads files, and how `auto` keeps it. Assumed: the model of the import; `public`, `meta` and `all` are not in it.
- `builder/proof`: a run that is stopped at any moment and started again takes no old compile for a new one. Assumed: no two hashes collide, and Lean answers the same for the same input. Known gap: when only a proof changes, the files above it are kept, but the old proof may have made a helper (such as `g.eq_1`) that one of them names. Lean does not notice this, `leanchecker` does. `OLD` and `OWED` keep older results on purpose and are not covered. A repair is being tested.

## What we learnt
A full compile of gln is long, so most of this is about not compiling.
- **Ask the finished proofs, not the text.** The published proof terms say what each proof uses. Packed as flat tables (13.5 GB), all of gln can be asked in 9 minutes on one thread.
- **The terms do not say everything.** A name in a `simp` list, an `open` or a tactic may leave no trace in the finished proof. So a deletion is a guess until Lean has compiled the files that could notice.
- **Lean can note what it asked for.** In 15 files it asked for 990 of our names; 399 of them stood neither in its index (`.ilean`) nor in its own counters. With such notes, a round of deletions has to compile only the files that asked for a deleted name. That is strong evidence, not a proof.
- **A deletion can be cut out of the compiled file.** Of 896 files, 877 got exactly the constants of a real compile, in 8.5 seconds instead of 83 minutes. Good enough as a check in between; the full compile has the last word.
- **Most compiles of unedited files change nothing:** of 13,082 such files, 13,033 came out with the same constants. They cost 14.6 hours of processor time.
- **Put what falls together side by side.** In one order of all declarations, everything that falls with X is the unbroken stretch behind X. What an edit frees is then one subtraction, 0.05 ms on average.
- **Copied definitions hide copied theorems.** 147,005 lines stand in gln again, word for word up to bound names, and most of them were missing from our list of equal statements. The likely reason: they speak of two copies of one definition, so for Lean they differ. Merge the definitions first, from the bottom up.
- **Rules edit, never an LLM.** An LLM helps to write and check the rules. Every change that fails is put back with its cause, and we turn causes into rules with a test each.

What did not work:
- Keeping every declaration whose last name occurs as a word somewhere: too careful. In one folder 368 more went once a word counted only where it can mean the declaration.
- Halving a failing set of edits until the guilty one is found, as the usual way: in four runs 333 tries took three times as long as the normal builds. Reading Lean's message first is cheaper; halving now has a limit.
- Comparing compiled files byte by byte: 40 of 100 differed though nothing was wrong. Lean writes counters into them that depend on what the same process compiled before.

Not here yet: the cutting of compiled files and the merging of whole copied folders.

## `export` on all of gln
The [export of the original](https://math.mit.edu/~drew/gln/exports/Results-solution.ndjson.zst) has 12,186,304,173 bytes, sha256 `257599ce1ff67123c6f83d8e811325f8a4a8e78fc0b979e37ea6f631adcb9594`. The tables take 13 GB more.
```
(cd export && cargo build --release)
export/target/release/export pack Results-solution.ndjson.zst pack
mkdir facts && export/target/release/export facts pack facts
```
`facts/facts.tsv` has a row for every constant, `facts/cited` who uses whom. Without arguments the program lists its other commands.

## Limits
- Needs a `lakefile.toml`. After a change of Lean or Mathlib start with a new work folder.
- A theorem that holds by `rfl` stays, since `simp` can use it without a trace.
- The switches `--names` and `--cure` of `auto` need a program that `auto/names/mk.sh` compiles.
