#!/usr/bin/env bash
# Proves the order's checkers and compiles them: build/check (CHECKER of `export order`). LEAN: the compiler (default: `lean` on PATH).
set -euo pipefail
cd "$(dirname "$0")"; T=$("${LEAN:-lean}" --print-prefix)/bin; rm -rf build; mkdir -p build; W=$PWD/build
run() { local x=$1; shift; LEAN_PATH=$W nice -n 19 bwrap --unshare-net --unshare-pid --die-with-parent --ro-bind / / --dev /dev --proc /proc --tmpfs /tmp --bind "$W" "$W" --chdir "$PWD" "$T/$x" "$@"; }
for f in Order Count Merge Groups Raw Agree Hold; do run lean -j1 -DautoImplicit=false -DwarningAsError=true -o build/$f.olean -c build/$f.c $f.lean; done
printf 'import Raw\nimport Agree\nimport Hold\n#print axioms Struct.Rules.agree\n#print axioms Struct.never_too_many\n#print axioms Struct.drop_ok\n#print axioms Struct.folded_set\n#print axioms Struct.real_stretch_ok\n#print axioms Struct.stretch_ok\n#print axioms Struct.order_ok\n#print axioms Struct.lines_ok\n#print axioms Struct.out_ok\n#print axioms Struct.undo_ok\n#print axioms Struct.Hold.safe\n#print axioms Struct.Hold.chain\n#print axioms Struct.Hold.largest\n#print axioms Struct.Hold.graph\n#print axioms Struct.Hold.Tab.check_ok\n#print axioms Struct.Hold.Words.loose_ok\n#print axioms Struct.Hold.Words.loose_too_much\n#print axioms Struct.Hold.Words.reason_ok\n' > build/Axioms.lean
run lean build/Axioms.lean > build/axioms.txt; [ "$(grep -c depend build/axioms.txt)" = 18 ] || { cat build/axioms.txt; exit 1; }
if tr '\n' ' ' < build/axioms.txt | grep -o '\[[^]]*\]' | tr -d '[] ' | tr ',' '\n' | grep -vxE 'propext|Classical\.choice|Quot\.sound'; then echo "FAILED: other axioms"; exit 1; fi
run lean -j1 -c build/Run.c Run.lean; run leanc -O2 -o build/check build/{Order,Count,Merge,Groups,Raw,Run}.c; echo "$W/check"
run lean -j1 -c build/Held.c Held.lean; run leanc -O2 -o build/held build/{Order,Count,Merge,Groups,Raw,Agree,Hold,Held}.c; echo "$W/held"
