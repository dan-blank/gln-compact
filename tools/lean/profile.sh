#!/usr/bin/env bash
# profile.sh STAGE SRC RELEASE DEPS WORK: a still faster Lean, laid out by counts from real files. Stages, in this order: gen, ins, opt. SRC RELEASE DEPS: as for
# build.sh, all three times the same SRC (the counts hang on its path). WORK: a folder for the parts; the result is WORK/out.
# TRAIN (for gen and ins): a command that compiles some typical files with the Lean in $LEAN, one process after the other or one for all; it must be able to write
# under WORK (so not builder/build.py: it closes everything but its own OUT). JOBS=8. FLAGS as in build.sh.
#   gen: the C++ with counters (clang, -fprofile-generate), TRAIN, then the C++ again with the counts (-fprofile-use)
#   ins: BOLT puts counters into the whole library, the parts written in Lean too; TRAIN, about five times slower than usual
#   opt: BOLT puts blocks and functions into the order they are used in, what is never used apart
set -euo pipefail; here=$(cd "$(dirname "$0")" && pwd); X=${1:?stage}; S=$(realpath "$2"); T=$(realpath "$3"); D=$(realpath "$4"); mkdir -p "$5"; W=$(realpath "$5")
llvm() { local x=$1; shift; LD_LIBRARY_PATH=$D/llvm/lib/x86_64-unknown-linux-gnu:$D/llvm/lib "$D/llvm/bin/$x" "$@"; }
make() { FLAGS="${FLAGS:-} $2" LINK="-Wl,--emit-relocs ${3:-}" "$here/build.sh" "$S" "$T" "$D" "$W/$1"; }
train() { [ -n "${TRAIN:-}" ] || { echo "TRAIN is not set" >&2; exit 1; }; LEAN=$W/$1/bin/lean bash -c "$TRAIN" > "$W/$1.log" 2>&1 || { tail -5 "$W/$1.log"; echo "TRAIN failed: $W/$1.log" >&2; exit 1; }; }
so=lib/lean/libleanshared.so
case $X in
gen) rm -rf "$W"/{g,o,counts,cxx.profdata}; mkdir "$W/counts"
  make g "-fprofile-generate=$W/counts" "-Wl,-u,__llvm_profile_runtime $(ls "$D"/llvm/lib/clang/22/lib/*/libclang_rt.profile.a)"
  export LLVM_PROFILE_FILE=$W/counts/%p.profraw; train g; unset LLVM_PROFILE_FILE; llvm llvm-profdata merge -o "$W/cxx.profdata" "$W"/counts/*.profraw
  make o "-fprofile-use=$W/cxx.profdata"; rm -rf "$W"/{g,counts};;
ins) rm -rf "$W"/{i,jumps}; mkdir "$W/jumps"; cp -a "$W/o" "$W/i"; rm "$W/i/$so"
  # builder/memo.c compares the first bytes of mkGeneratorNode? (instance memory): that one stays as it is
  llvm llvm-bolt "$W/o/$so" -instrument -instrumentation-file="$W/jumps/l" -instrumentation-file-append-pid -skip-funcs=l_Lean_Meta_SynthInstance_mkGeneratorNode_x3f -o "$W/i/$so" > "$W/ins.log" 2>&1
  train i; llvm merge-fdata "$W"/jumps/l.*.fdata > "$W/jumps.fdata"; rm -rf "$W"/{i,jumps};;
opt) rm -rf "$W/out"; cp -a "$W/o" "$W/out"; rm -rf "$W/out/$so" "$W/out"/{o,gen}
  llvm llvm-bolt "$W/o/$so" -data="$W/jumps.fdata" -o "$W/out/$so" -reorder-blocks=ext-tsp -reorder-functions=cdsort -split-functions -split-all-cold -dyno-stats > "$W/opt.log" 2>&1 # no -split-eh: exceptions break
  grep 'taken branches' "$W/opt.log" | tail -1; echo "ready: $W/out/bin/lean";;
*) echo "what is $X?" >&2; exit 1;;
esac
