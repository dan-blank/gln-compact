#!/usr/bin/env bash
# check.sh [BUILD.PY [HISTORIES]] (default: the builder in the folder above, 1000): compiles the proof, prints its axioms, compares the rule in BUILD.PY with Lean, and sees that planted bugs are noticed. LEAN: the compiler (default: `lean` on PATH). WORK: where it works, made anew (default: work/ here).
set -uo pipefail; H=$(cd "$(dirname "$0")" && pwd); B=$(realpath "${1:-$H/../build.py}"); N=${2:-1000}; W=${WORK:-$H/work}; LEAN=$(realpath "$(command -v "${LEAN:-lean}")"); export LEAN
rm -rf "$W"; mkdir -p "$W"; cp "$H"/*.py "$H"/*.lean "$H/../proof/Once.lean" "$W"; cd "$W"; [ -n "${LAKEFILE:-}" ] || { echo 'name = "t"' > lake.toml; export LAKEFILE=$W/lake.toml; }; export LEAN_PATH=$W
"$LEAN" -j1 -DautoImplicit=false -DwarningAsError=true -o Once.olean -c Once.c Once.lean || exit 1
"$LEAN" -j1 -DautoImplicit=false Axioms.lean > axioms.txt; [ "$(grep -c depend axioms.txt)" = "$(grep -c '^#print' Axioms.lean)" ] && ! grep -qE 'sorryAx|ofReduceBool|trustCompiler' axioms.txt || { echo "FAILED: axioms"; exit 1; }
"$LEAN" -j1 -DautoImplicit=false -c OnceRun.c OnceRun.lean && "$(dirname "$LEAN")/leanc" -O2 -o run Once.c OnceRun.c || exit 1
nice -n 19 python3 -I runs.py "$B" "$N" 11 || { echo FAILED; exit 1; }
python3 -I plant.py "$B" || { echo "FAILED: plant"; exit 1; }
nice -n 19 python3 -I killed.py "$B" || { echo "FAILED: killed"; exit 1; }
STEPS=60 nice -n 19 python3 -I runs.py "$B" 700 11 || { echo "FAILED: kills at any step"; exit 1; }
NOTES=1 STEPS=60 nice -n 19 python3 -I runs.py "$B" 600 11 || { echo "FAILED: notes"; exit 1; }
if NOTES=1 STEPS=60 nice -n 19 python3 -I runs.py bugs/notes.py 600 11 > bug.txt 2>&1; then echo "planted notes: NOT NOTICED"; bad=1; else echo "planted notes: noticed; $(tail -1 bug.txt | cut -c1-110)"; fi
nice -n 19 python3 -I killed.py bugs/killed-fetch.py > bug.txt 2>&1; [ $? = 1 ] && grep -q ' wrong$' bug.txt && echo "planted killed-fetch: noticed; $(grep ' wrong$' bug.txt)" || { echo "planted killed-fetch: NOT NOTICED"; bad=1; }
if STEPS=60 nice -n 19 python3 -I runs.py bugs/killed-order.py 700 11 > bug.txt 2>&1; then echo "planted killed-order: NOT NOTICED"; bad=1; else echo "planted killed-order: noticed; $(tail -1 bug.txt | cut -c1-110)"; fi
for b in ${BUGS-bugs/*.py}; do case $b in */owed.py|*/killed-*|*/notes.py) continue;; esac
  if nice -n 19 python3 -I runs.py $b 200 11 > bug.txt 2>&1; then echo "planted $b: NOT NOTICED"; bad=1
  elif ! grep -qE "[1-9][0-9]* wrong|No such file.*/o/lib/F[0-9]+[.]olean" bug.txt; then echo "planted $b: NOT NOTICED, the test itself broke: $(tail -1 bug.txt | cut -c1-110)"; bad=1   # only a wrong result or a file started before its import counts
  else echo "planted $b: noticed; $(grep -oE "'needless'.*'alarms': [0-9]+|[0-9]+ differ; [0-9]+ wrong" bug.txt | tr '\n' ' ')$(tail -1 bug.txt | cut -c1-110)"; fi; done
[ -z "${bad-}" ] && echo "== all passed"
