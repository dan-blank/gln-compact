#!/usr/bin/env bash
# Compiles `worker`, the process in which build.py compiles many files with Mathlib loaded once, and `asked.so`, which notes what Lean asked for (ASKED=1).
# And `reuse` (tool/reuse), which says whether an old result would come out again: for REUSE and HEADS of build.py; needs `cargo` on PATH.
# LEAN: the compiler (default: `lean` on PATH). CC: a C compiler (default: cc). Without `worker` build.py compiles every file alone; without CC there is no `asked.so`.
set -euo pipefail; cd "$(dirname "$0")"; T=$("${LEAN:-lean}" --print-prefix); d=$(mktemp -d); trap 'rm -rf "$d"' EXIT
"$T/bin/lean" -c "$d/Worker.c" -o "$d/Worker.olean" Worker.lean; "$T/bin/leanc" -O3 -o worker "$d/Worker.c" -rdynamic -lleanshared; echo "$PWD/worker"
if command -v cargo > /dev/null; then (cd ../reuse; cargo build --release --quiet; echo "$PWD/target/release/reuse"); else echo "no cargo: no reuse, so build.py refuses REUSE" >&2; fi
cc=${CC:-cc}; command -v "$cc" > /dev/null || { echo "no C compiler ($cc): no asked.so" >&2; exit 0; }
"$T/bin/lean" -j1 -c "$d/Ask.c" -o "$d/Ask.olean" Ask.lean; "$cc" -O2 -DNDEBUG -fPIC -c -fno-stack-protector -fvisibility=hidden -I"$T/include" -o "$d/asked.o" asked.c
"$T/bin/leanc" -shared -fPIC -O2 -DNDEBUG -fvisibility=hidden -o asked.so "$d/asked.o" "$d/Ask.c" -lleanshared -lpthread; echo "$PWD/asked.so"
