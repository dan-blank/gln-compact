// memo.c: puts Memo.synth (Memo.lean) in the place of Lean.Meta.synthInstanceCore?: a jump at its entry in libleanshared.so (-Bsymbolic: it cannot be interposed). The old body is never called again.
#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdint.h>
#include <string.h>
#include <stdlib.h>
#include <time.h>
#include <unistd.h>
#include <sys/mman.h>
#include <sys/syscall.h>
#include <lean/lean.h>
extern lean_object *memo_synth(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static __thread uint32_t depth;
// Lean lends the four last arguments (its compiled code says so), an exported function gets them for good
static lean_object *synth(lean_object *t, lean_object *n, lean_object *c, lean_object *s, lean_object *cc, lean_object *cs) { lean_inc(c); lean_inc(s); lean_inc(cc); lean_inc(cs); return memo_synth(t, n, c, s, cc, cs); }
// what the running search of this thread has asked (an `Option (Array Name)` of Lean; 0: none)
static __thread lean_object *asked;
lean_object *memo_swap(lean_object *a) { lean_object *o = asked ? asked : lean_box(0); asked = lean_is_scalar(a) ? 0 : a; return o; }
extern lean_object *memo_note(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
typedef lean_object *(*gen)(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static uint8_t *old;   // the first 14 bytes of `mkGeneratorNode?` (pushes and `sub rsp`: they may stand anywhere) and a jump to the rest
static lean_object *node(lean_object *k, lean_object *m, lean_object *c, lean_object *s, lean_object *cc, lean_object *cs) {
  if (asked) { lean_inc(k); lean_inc(c); lean_inc(s); lean_inc(cc); lean_inc(cs); lean_object *r = memo_note(k, c, s, cc, cs);
    if (lean_io_result_is_error(r)) abort(); lean_dec(r); }
  return ((gen)(void*)old)(k, m, c, s, cc, cs);
}
static void jump(uint8_t *f, void *t) { f[0] = 0x48; f[1] = 0xB8; memcpy(f + 2, &t, 8); f[10] = 0xFF; f[11] = 0xE0; }   // mov rax,t; jmp rax
static int put(uint8_t *f, void *t) { uint8_t *pg = (uint8_t*)((uintptr_t)f & ~4095ul); if (mprotect(pg, 8192, 7)) return 0; jump(f, t); mprotect(pg, 8192, 5); return 1; }
uint8_t memo_install(size_t unused) {
  static const uint8_t want[14] = {0x55, 0x41, 0x57, 0x41, 0x56, 0x41, 0x55, 0x41, 0x54, 0x53, 0x48, 0x83, 0xEC, 0x28};
  uint8_t *f = dlsym(RTLD_DEFAULT, "l_Lean_Meta_synthInstanceCore_x3f"), *g = dlsym(RTLD_DEFAULT, "l_Lean_Meta_SynthInstance_mkGeneratorNode_x3f"); if (!f || !g || memcmp(g, want, 14)) return 0;
  old = mmap(0, 4096, 7, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0); if (old == MAP_FAILED) return 0;
  memcpy(old, g, 14); jump(old + 14, g + 14); mprotect(old, 4096, 5);
  return put(g, node) && put(f, synth);
}
uint64_t memo_cpu(void) { struct timespec t; clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t); return t.tv_sec * 1000000000ull + t.tv_nsec; }
uint32_t memo_enter(uint32_t d) { uint32_t o = depth; depth += d; return o; }
uint32_t memo_tid(void) { return syscall(SYS_gettid); }
// The end of the worker, called first in its main. `exit` in a thread (a file that calls it, lean_internal_panic when there is no memory) flushes every stream of C and waits for the lock of stdin, which the main thread holds as long as
// it waits for the next line: then nothing ends and every thread that opens a file waits too. This handler runs before that and before all destructors, and ends the process with its code. Results are flushed when they are written.
static void quit(int code, void *unused) { _exit(code); }
uint8_t worker_quit(size_t unused) { return on_exit(quit, 0) == 0; }
