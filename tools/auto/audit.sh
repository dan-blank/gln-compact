#!/usr/bin/env bash
# audit.sh SRC OUT LIST control|reuse N [LOT]: compiles N files drawn by lot once more and compares; rows "why, file, same|different|failed" go to OUT/audit.tsv, which `auto trip` reads.
# control: files this run compiled, again WITHOUT notes. reuse: files that were taken over (OUT/start.tsv, or the list in FROM), so nothing is taken from the store here.
# Same environment as the run (LEAN, PROJECTS, LAKEFILE, LINT, EXTRA, BUILDER). SAME: the comparison (default: every byte; for merges the one of `reuse`, which leaves out positions).
# It may run beside the run: it only reads there. Exit 0: all the same.
set -euo pipefail
S=$(realpath "$1"); O=$(realpath "$2"); L=$(realpath "$3"); W=$4; N=$5; Z=${6:-1}; A=$O/audit/$W-$Z; [ ! -e "$A" ] || { echo "$A is there: take another LOT"; exit 2; }; mkdir -p "$A"; touch "$O/audit.tsv"
case $W in
  control) awk -F'\t' '$2=="ok" && $3>0 {print $1}' "$O/times.tsv";;
  reuse) if [ -n "${FROM:-}" ]; then cat "$FROM"; else awk -F'\t' '$2=="finished" || $2=="from the store" {print $1}' "$O/start.tsv"; fi;;
  *) exit 2;; esac | sort -u | comm -12 - <(sort "$L") | comm -23 - <(cut -f2 "$O/audit.tsv" | sort -u) |
  while read -r f; do m=${f%.lean}; [ ! -e "$O/lib/$m.olean" ] || echo "$f"; done | shuf -n "$N" --random-source=<(yes "$Z") > "$A/list"
[ -s "$A/list" ] || { echo "nothing to draw from"; exit 2; }
env -u ASKED -u INDEX -u OWED -u EARLY -u MISSING_MAX -u OLD STORE= ILEAN=1 MORE_LIB="$O/lib" nice -n 19 python3 -I "$BUILDER" "$S" "$A" "$A/list" "${JOBS:-1}" > "$A/out" 2>&1 || { e=$?; [ $e = 1 ] && grep -q "; compiled now " "$A/out" || { echo "the builder broke off ($e), nothing was compared: $A/out"; exit 2; }; }   # 1: some of these files failed; that is a row below
bad=0; while read -r f; do m=${f%.lean}; r=same
  if [ ! -e "$A/lib/$m.olean" ]; then r=failed; else for x in "$O/lib/$m".olean*; do ${SAME:-cmp -s} "$x" "$A/lib/$m${x#"$O/lib/$m"}" || r=different; done; fi
  [ $r = same ] || bad=1; printf '%s\t%s\t%s\n' "$W" "$f" "$r" >> "$O/audit.tsv"; done < "$A/list"
cut -f1,3 "$O/audit.tsv" | sort | uniq -c; exit $bad
