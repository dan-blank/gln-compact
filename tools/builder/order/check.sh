#!/usr/bin/env bash
# check.sh [BUILD.PY [HISTORIES]] (default: the builder in the folder above, 1000): compiles the proof, prints its axioms, compares the rule in BUILD.PY with Lean, and sees that planted bugs are noticed. LEAN: the compiler (default: `lean` on PATH). WORK: where it works, made anew (default: work/ here).
set -uo pipefail; H=$(cd "$(dirname "$0")" && pwd); B=$(realpath "${1:-$H/../build.py}"); N=${2:-1000}; W=${WORK:-$H/work}; LEAN=$(realpath "$(command -v "${LEAN:-lean}")"); export LEAN
rm -rf "$W"; mkdir -p "$W"; cp "$H"/*.py "$H"/*.lean "$H/../proof/Once.lean" "$W"; cd "$W"; [ -n "${LAKEFILE:-}" ] || { echo 'name = "t"' > lake.toml; export LAKEFILE=$W/lake.toml; }; export LEAN_PATH=$W
"$LEAN" -j1 -DautoImplicit=false -DwarningAsError=true -o Once.olean -c Once.c Once.lean || exit 1
"$LEAN" -j1 -DautoImplicit=false Axioms.lean > axioms.txt; [ "$(grep -c depend axioms.txt)" = "$(grep -c '^#print' Axioms.lean)" ] && ! grep -qE 'sorryAx|ofReduceBool|trustCompiler' axioms.txt || { echo "FAILED: axioms"; exit 1; }
"$LEAN" -j1 -DautoImplicit=false -c OnceRun.c OnceRun.lean && "$(dirname "$LEAN")/leanc" -O2 -o run Once.c OnceRun.c || exit 1
python3 -I plant.py "$B" || { echo "FAILED: plant"; exit 1; }
# Every part below works in folders of its own and writes to parts/NAME; JOBS (6) at a time; they are read in the order they were given.
mkdir -p parts; export B W; parts=()
part() { parts+=("$1"); printf '%s\0' "$1" "$2" >> parts.list; }   # NAME COMMAND
half=$((N/2)); part "once 1" "python3 -I runs.py '$B' $half 11"; part "once 2" "python3 -I runs.py '$B' $((N-half)) 12"   # two halves with different seeds
part "killed" "python3 -I killed.py '$B'"; part "kills at any step" "STEPS=60 python3 -I runs.py '$B' 700 11"; part "notes" "NOTES=1 STEPS=60 python3 -I runs.py '$B' 600 11"
part "planted notes" "NOTES=1 STEPS=60 python3 -I runs.py bugs/notes.py 600 11"; part "planted killed-fetch" "python3 -I killed.py bugs/killed-fetch.py"; part "planted killed-order" "STEPS=60 python3 -I runs.py bugs/killed-order.py 700 11"
for b in ${BUGS-bugs/*.py}; do case $b in */owed.py|*/killed-*|*/notes.py) ;; *) part "planted $b" "python3 -I runs.py $b 200 11";; esac; done
xargs -0 -n 2 -P "${JOBS:-6}" bash -c 'o="parts/${1//[ \/]/_}"; nice -n 19 bash -c "$2" > "$o" 2>&1; echo $? > "$o.exit"' - < parts.list
for p in "${parts[@]}"; do o="parts/${p//[ \/]/_}"; e=$(cat "$o.exit" 2> /dev/null || echo none); t=$(tail -1 "$o" | cut -c1-110)
  case $p in
    planted*) if [ "$e" = 0 ]; then echo "$p: NOT NOTICED"; bad=1
      elif [ "$e" = none ]; then echo "$p: NOT NOTICED, it never ran"; bad=1
      elif [ "$p" = "planted killed-fetch" ]; then if [ "$e" = 1 ] && grep -q ' wrong$' "$o"; then echo "$p: noticed; $(grep ' wrong$' "$o")"; else echo "$p: NOT NOTICED"; bad=1; fi
      elif [[ $p == *bugs/* ]] && ! grep -qE "[1-9][0-9]* wrong|No such file.*/o/lib/F[0-9]+[.]olean" "$o"; then echo "$p: NOT NOTICED, the test itself broke: $t"; bad=1   # only a wrong result or a file started before its import counts
      else echo "$p: noticed; $(grep -oE "'needless'.*'alarms': [0-9]+|[0-9]+ differ; [0-9]+ wrong" "$o" | tr '\n' ' ')$t"; fi;;
    *) cat "$o"; [ "$e" = 0 ] || { echo "FAILED: $p"; bad=1; };;
  esac; done
[ -z "${bad-}" ] && echo "== all passed"
