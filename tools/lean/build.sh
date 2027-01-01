#!/usr/bin/env bash
# build.sh SRC RELEASE DEPS OUT: compiles the C++ of Lean from SRC/src (apply.sh) with the compiler and flags of the release
# (CMakeLists.txt, preset "release", clang 22.1.4 of lean-llvm) and links OUT/lib/lean/libleanshared.so with the Lean parts of
# the release; the rest of OUT are links into RELEASE, the unpacked lean-4.34.1-linux. DEPS: fetch.sh. JOBS=8. FLAGS, LINK: more flags to compile, to link.
# Runs without network in bwrap; /tmp is empty there, so no argument may lie under it.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
S=$(realpath "$1"); T=$(realpath "$2"); D=$(realpath "$3"); mkdir -p "$4"; O=$(realpath "$4"); JOBS=${JOBS:-8}
if [ -z "${IN:-}" ]; then exec env IN=1 bwrap --unshare-net --unshare-pid --die-with-parent --ro-bind / / --dev /dev --proc /proc --tmpfs /tmp --bind "$O" "$O" --chdir "$O" bash "$here/$(basename "$0")" "$S" "$T" "$D" "$O"; fi
mkdir -p "$O"/{o,gen/lean,lib/lean}; sed 's/@GIT_SHA1@/5045d0056413266e57c625dcd7c365b10e377c52/' "$S/src/githash.h.in" > gen/githash.h; cp "$T/include/lean/"{version.h,config.h,mimalloc.h} gen/lean/
# ffi.cpp only holds the flags of `leanc`: the object of the release
(cd o; "$T/bin/llvm-ar" x "$T/lib/lean/libleancpp.a" ffi.cpp.o; mv ffi.cpp.o util_ffi.o)
CXX="$D/llvm/bin/clang++ --sysroot $D/llvm -idirafter $D/glibc/include -I$D/gmp -I$D/libuv/include -I$D/openssl/include -I$O/gen -I$S/src -I$S/src/include -I$D/mi/include"
F="-D LEAN_USE_GMP -Wall -Wextra -std=c++20 -D LEAN_MMAP -D LEAN_CHECK_OLEAN_VERSION -ffp-contract=off -D LEAN_MULTI_THREAD -DLEAN_BUILD_TYPE=\"Release\" -DLEAN_EXPORTING -D__CLANG__ -fPIC -ftls-model=initial-exec -fvisibility=hidden -fvisibility-inlines-hidden -O3 -DNDEBUG ${FLAGS:-}"
export LD_LIBRARY_PATH=$D/llvm/lib/x86_64-unknown-linux-gnu:$D/llvm/lib
one(){ p=$1; o=o/$(echo "${p%.*}" | tr / _).o; shift; $CXX $F "$@" -c "$SRCF" -o "$o" 2> "$o.log" || { echo "FAIL $p"; head -20 "$o.log"; exit 1; }; }
export CXX F O S D; export -f one
{ (cd "$S/src"; ls runtime/*.cpp runtime/uv/*.cpp util/*.cpp kernel/*.cpp library/*.cpp library/constructions/*.cpp initialize/init.cpp); echo static.c; } |
 xargs -P "$JOBS" -I{} bash -c 'case {} in util/ffi.cpp) ;; static.c) SRCF=$D/mi/src/static.c one static.c -x c++ -DMI_SHARED_LIB -DMI_SHARED_LIB_EXPORT -O3 -DNDEBUG -DMI_WIN_NOREDIRECT -DMI_SECURE=0 -Wno-unused-function -Wno-deprecated;; *) SRCF=$S/src/{} one {};; esac'
[ -n "${NOLINK:-}" ] && exit 0
unset LD_LIBRARY_PATH; rm -rf lib bin; mkdir -p lib/lean bin
"$T/bin/clang" -shared -fuse-ld=lld -Wl,--threads=2 --sysroot="$T" -L "$T/lib" -L "$T/lib/glibc" -nostdlib "$T/lib/crti.o" "$T"/lib/clang/22/lib/*/clang_rt.crtbegin*.o -o lib/lean/libleanshared.so o/*.o \
 -Wl,--whole-archive "$T"/lib/lean/lib{Init,Std,Lean}.a -Wl,--no-whole-archive -Wl,-soname=libleanshared.so -Wl,-Bsymbolic -Wl,--gc-sections '-Wl,-rpath=$ORIGIN/..:$ORIGIN' ${LINK:-} \
 -Wl,-Bstatic -lc++ -lc++abi -Wl,-Bdynamic -Wl,--as-needed -lm -Wl,--no-as-needed -lc -lc_nonshared -Wl,--as-needed -l:ld.so -Wl,--no-as-needed -lpthread_nonshared -lpthread -ldl -lrt -Wl,--as-needed -Wl,-Bstatic -lgmp -lunwind -luv -lssl -lcrypto -Wl,-Bdynamic -Wl,--no-as-needed $(ls "$T"/lib/clang/22/lib/*/*builtins*.a) "$T"/lib/clang/22/lib/*/clang_rt.crtend*.o "$T/lib/crtn.o"
# the rest of the release, by links: bin/ must be real files, Lean finds its home from its own path
cp "$T/bin/"{lean,leanc,leanir} bin/ 2>/dev/null; for x in clang ld.lld llvm-ar lake leantar cadical leanchecker leanmake; do ln -s "$T/bin/$x" bin/; done
for x in "$T"/lib/*; do [ "$(basename "$x")" = lean ] || ln -s "$x" lib/; done; for x in "$T"/lib/lean/*; do [ "$(basename "$x")" = libleanshared.so ] || ln -s "$x" lib/lean/; done; for x in include share src; do ln -sfn "$T/$x" $x; done
ls -la lib/lean/libleanshared.so
