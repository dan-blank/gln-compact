#!/usr/bin/env bash
# proofs.sh: compiles every proof of this folder with Lean, looks at the axioms, and compares `export plan` with its proved rule on random cases. About 2 minutes. LEAN: the compiler (default: `lean` on PATH).
set -euo pipefail; cd "$(dirname "$0")"; L=$("${LEAN:-lean}" --print-prefix)/bin/lean; W=$(mktemp -d); trap 'rm -rf "$W"' EXIT
export/proof/check.sh "${1:-20000}"; export/proof/order/build.sh; auto/rows/build.sh
for f in auto/LoadOrder auto/rows/Rows builder/proof/Once builder/proof/Big builder/proof/Cut builder/proof/Official builder/proof/Memory builder/proof/PerDecl reuse/Reuse reuse/Heads auto/Trip auto/Alarm auto/Audit; do n=$(basename "$f")
  { cat "$f.lean"; printf '\nopen Lean in\nrun_cmd do\n  for (n, c) in (← getEnv).constants.map₂.toList do\n    if c matches .thmInfo _ then\n      for a in ← collectAxioms n do\n        unless [``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "{n}: {a}"\n'; } > "$W/$n.lean"
  grep -q '^import Lean$' "$W/$n.lean" || sed -i "0,/^import \|^namespace \|^\/-/{0,/^/{s/^/import Lean\n/}}" "$W/$n.lean"
  (cd "$W"; LEAN_PATH=$W nice -n 19 "$L" -j1 -DautoImplicit=false -o "$n.olean" "$n.lean"); echo "$f.lean: proved, no other axioms than Lean's own three"
done; echo "== all proofs passed"
