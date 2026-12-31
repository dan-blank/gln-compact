#!/usr/bin/env bash
# tables-readers.sh LEAN [SOURCES ..]: every function of Lean that touches monoExt, baseExt, customEliminatorExt or calls the hooked functions (from the machine code), and every line of SOURCES that names them.
# Differs from readers.txt / sources.txt beside it: another reader, `TablesReadHere` has to be looked at again (exit 1).
set -euo pipefail; D=$(dirname "$(readlink -f "$0")"); L=$1; shift; t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
F='l_Lean_Compiler_LCNF_getDeclCore_x3f|l_Lean_SMap_find_x3f___at___00Lean_Meta_getCustomEliminator_x3f_spec__1___redArg|l_Lean_Meta_getCustomEliminator_x3f|l_Lean_Meta_getCustomEliminators(___redArg)?'
objdump -d --no-show-raw-insn "$L/lib/lean/libleanshared.so" | awk -v f="$F" '/^[0-9a-f]+ </{n=$2;next} $0 ~ "<(l_Lean_Compiler_LCNF_(monoExt|baseExt)|l_Lean_Meta_customEliminatorExt)>" || $0 ~ "(call|jmp) .*<("f")>"{print n"\t"$NF}' | LC_ALL=C sort -u > "$t/readers.txt"
for s in "$L/src/lean" "$@"; do (cd "$s"; grep -rnoE --include=*.lean '\b(monoExt|baseExt|getDeclCore\?|getMonoDecl\?|getBaseDecl\?|getDeclAt\?|customEliminatorExt|getCustomEliminators?\??)' . || true); done | sed 's/:[0-9]*:/\t/' | LC_ALL=C sort | uniq -c > "$t/sources.txt"
r=0; for x in readers sources; do [ -e "$D/$x.txt" ] || cp "$t/$x.txt" "$D/$x.txt"; diff "$D/$x.txt" "$t/$x.txt" || r=1; done; wc -l "$D/readers.txt" "$D/sources.txt" | head -2; exit $r
