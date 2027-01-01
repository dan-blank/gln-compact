#!/usr/bin/env bash
# Compiles `worker`, the process in which build.py compiles many files with Mathlib loaded once, and `asked.so`, which notes what Lean asked for (ASKED=1).
# And `reuse` (tool/reuse), which says whether an old result would come out again: for REUSE and HEADS of build.py; needs `cargo` on PATH.
# Memo.lean, memo.c: the memory for instance searches (MEMO=1), part of `worker`; memo.c also has the way its process ends.
# LEAN: the compiler (default: `lean` on PATH). CC: a C compiler (default: cc). Without `worker` build.py compiles every file alone; without CC there is no `asked.so`.
set -euo pipefail; cd "$(dirname "$0")"; T=$("${LEAN:-lean}" --print-prefix); d=$(mktemp -d); trap 'rm -rf "$d"' EXIT
cc=${CC:-cc}; "$T/bin/lean" -c "$d/Memo.c" -o "$d/Memo.olean" Memo.lean; LEAN_PATH=$d "$T/bin/lean" -c "$d/Worker.c" -o "$d/Worker.olean" Worker.lean
if command -v "$cc" > /dev/null; then "$cc" -O2 -DNDEBUG -c -fno-stack-protector -I"$T/include" -o "$d/memo.o" memo.c 2> "$d/err" || { cat "$d/err" >&2; exit 1; }
else echo '#include <lean/lean.h>
int on_exit(void (*)(int, void*), void*); void _exit(int); static void quit(int c, void *u) { _exit(c); } uint8_t worker_quit(size_t u) { return on_exit(quit, 0) == 0; }
uint8_t memo_install(size_t u) { return 0; } uint64_t memo_cpu(void) { return 0; } uint32_t memo_enter(uint32_t d) { return 0; } uint32_t memo_tid(void) { return 0; } lean_object *memo_swap(lean_object *a) { return lean_box(0); }' > "$d/none.c"; "$T/bin/leanc" -O2 -DNDEBUG -c -o "$d/memo.o" "$d/none.c"; fi   # without a C compiler the worker refuses MEMO
"$T/bin/leanc" -O3 -o worker "$d/Worker.c" "$d/Memo.c" "$d/memo.o" -rdynamic -lleanshared; echo "$PWD/worker"
if command -v cargo > /dev/null; then (cd ../reuse; cargo build --release --quiet; echo "$PWD/target/release/reuse"); else echo "no cargo: no reuse, so build.py refuses REUSE" >&2; fi
command -v "$cc" > /dev/null || { echo "no C compiler ($cc): no asked.so" >&2; exit 0; }
"$T/bin/lean" -j1 -c "$d/Ask.c" -o "$d/Ask.olean" Ask.lean; "$cc" -O2 -DNDEBUG -fPIC -c -fno-stack-protector -fvisibility=hidden -I"$T/include" -o "$d/asked.o" asked.c
"$T/bin/leanc" -shared -fPIC -O2 -DNDEBUG -fvisibility=hidden -o asked.so "$d/asked.o" "$d/Ask.c" -lleanshared -lpthread; echo "$PWD/asked.so"
