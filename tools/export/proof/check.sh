#!/usr/bin/env bash
# The check of the rule of `export plan`: compiles the proof (Plan.lean, More.lean), prints its axioms, compares the rule, compiled from Lean (Run.lean), with the
# checker (../src/plan.rs) on random cases, and sees that a bug planted in a copy of the checker is noticed. check.sh [CASES, default 100000]. Needs `cargo` on PATH, and `lean` there or in LEAN.
# Lean, and what it compiles, runs without network and writes only in ../target/proof.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
T=$("${LEAN:-lean}" --print-prefix); n=${1:-100000}; seed=20261231
(cd "$here/.." && cargo build --release --quiet); rust=$(cd "$here/.." && pwd)/target/release/export
W=$here/../target/proof; mkdir -p "$W"; W=$(cd "$W" && pwd); rm -rf "$W"/{cases,planted,bug}
cp "$here"/{Plan,More,Axioms,Run}.lean "$W"/
box() { LEAN_PATH=$W nice -n 19 bwrap --unshare-net --unshare-pid --die-with-parent --ro-bind / / --dev /dev --proc /proc --tmpfs /tmp --bind "$W" "$W" --chdir "$W" "$@"; }
lean() { box "$T/bin/lean" -j1 -DautoImplicit=false "$@"; }

echo "== proof"
lean -DwarningAsError=true -o Plan.olean -c Plan.c Plan.lean
lean -DwarningAsError=true More.lean
lean Axioms.lean | tee "$W/axioms.txt"
[ "$(grep -c 'depend' "$W/axioms.txt")" = "$(grep -c '^#print axioms' "$W/Axioms.lean")" ] || { echo "FAILED: not every theorem was reported" >&2; exit 1; }
if tr '\n' ' ' < "$W/axioms.txt" | grep -o '\[[^]]*\]' | tr -d '[]' | tr ',' '\n' | tr -d ' ' | grep -vxE 'propext|Classical\.choice|Quot\.sound'; then echo "FAILED: other axioms" >&2; exit 1; fi

lean -c Run.c Run.lean
box "$T/bin/leanc" -O2 -o run Plan.c Run.c

# compare CHECKER CASES FOLDER: the checker and the Lean program on the same cases; prints what `judge` says
compare() {
  nice -n 19 "$rust" random $seed 0 "$2" "$3" > /dev/null
  box "$W/run" < "$3/cases.txt" > "$3/lean.tsv"
  MADE=1 FROZEN=$3/frozen.json IMPORTS=$3/imports.tsv nice -n 19 "$1" plan "$3" "$3" "$3/OUT.tsv" "$3/plan.tsv" > "$3/log"
  nice -n 19 "$rust" judge "$3"
}

echo "== $n random cases"
compare "$rust" "$n" "$W/cases" > "$W/judge.txt"
head -1 "$W/judge.txt"; grep -A20 '^DIFFERENCES' "$W/judge.txt"
grep -q "^$n cases;" "$W/judge.txt" && grep -qx 'DIFFERENCES 0' "$W/judge.txt" || { echo "FAILED: see $W/judge.txt" >&2; exit 1; }

echo "== planted bug: what needs a deleted declaration is not reported"
mkdir "$W/bug"; cp -r "$here"/../{Cargo.toml,Cargo.lock,src} "$W/bug/"
old='if gone[c as usize] { bad.push(("needs-deleted"'; new='if false { bad.push(("needs-deleted"'
text=$(cat "$W/bug/src/plan.rs"); [[ $text == *"$old"* ]] || { echo "FAILED: the place for the bug is gone from plan.rs" >&2; exit 1; }
printf '%s\n' "${text/"$old"/"$new"}" > "$W/bug/src/plan.rs"
(cd "$W/bug" && CARGO_TARGET_DIR=$W/bug-target nice -n 19 cargo build --release --quiet 2> "$W/bug.log") || { cat "$W/bug.log" >&2; exit 1; }
compare "$W/bug-target/release/export" 5000 "$W/planted" > "$W/planted.txt"
grep '^DIFFERENCES' "$W/planted.txt"
grep -q '^DIFFERENCES [1-9]' "$W/planted.txt" || { echo "FAILED: the planted bug was not noticed" >&2; exit 1; }
rm -rf "$W"/{cases,planted,bug}
echo "== all passed"
