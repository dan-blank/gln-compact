// asked: every compile writes down which names of gln Lean asked its environment for. A library put before `lean` or the shared worker (LD_PRELOAD); neither is changed.
// At start it patches the entry of the lookup functions of libleanshared.so (-Bsymbolic: they cannot be interposed).
// One table per FILE, whatever thread asks: every environment of a file carries the same table name -> number of the module (const2ModIdx), made once per file at the import; its address is the file.
// ASKED=DIR: DIR/MODULE.asks, every question of the file whatever the answer (also: found nothing), 8 bytes each, sorted: mix(Lean's hash of the name * 2 + 1 for a namespace). For `reuse`: two names with one hash only make it say "compile" too often. Names with a part `_@` are left out (`hidden`).
// Before the names stand small numbers, which `reuse` asks for: 1 = these notes begin with the first question about the file's environment (older ones began after its imports were loaded); K << 16 | 16 bits of ASKED_STATE, K = 1 .. 4: what else the compile saw (build.py: `STATE`);
// 2 = two tables have keys of their own, beside those of the names: monoExt and baseExt pair(hash of the table's name, hash of the name asked), customEliminatorExt one key for (induction or cases, names of the types);
// 0 = HOLE: a question was asked in an environment of no known file while this file was open, or its notes were not opened twice (once before its imports were loaded, once by Lean itself). Such notes count for nothing.
// The worker opens the notes itself (mkEnv calls setMainModule before the imports are loaded). `lean` alone has one file: what it asks before setMainModule is kept (`mod` still empty) and goes on when the name comes.
// And DIR/MODULE.asked, written when the .olean is written: names one per line, an empty line, the namespaces asked for. ASKED_RED=1 (a file alone): a file that ends without .olean writes MODULE.asked-red.
#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdatomic.h>
#include <stdint.h>
#include <string.h>
#include <stdio.h>
#include <stdlib.h>
#include <unistd.h>
#include <pthread.h>
#include <sys/mman.h>
#include <lean/lean.h>
extern lean_object *ask_mod(lean_object*, lean_object*), *ask_str(lean_object*), *ask_main(lean_object*), *ask_hb(void), *ask_sethb(lean_object*); extern uint8_t ask_ns(lean_object*, lean_object*);
enum { NAME, SPACE, KEY, BEGIN, WRITE, ROOT, TABLE, STATE, ELIM, MORE = 512 };
#define LEVELS 10
#define CACHE 2048
typedef struct { size_t cap, cnt; _Atomic uint64_t s[]; } Tab;
typedef struct File { void *id; uint64_t salt; _Atomic int open; pthread_mutex_t m; _Atomic(Tab*) t[LEVELS]; int top; uint64_t holes; int calls; char *a[2]; size_t n[2], room[2]; char mod[512]; } File;
#define FILES (1 << 17)
static struct { _Atomic(void*) id; _Atomic(File*) f; } files[FILES];
static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER; static File *late[32]; static unsigned nlate, nbegun; static uint64_t nopen; static const char *dir; static int red;
static _Atomic uint64_t nobody, holes, roots, mores; static uint64_t state; static File *pre[16]; static unsigned npre; static int say;   // ASKED_SAY=1: how many names only the maps showed
static __thread __attribute__((tls_model("initial-exec"))) struct { uint64_t *c; void *id; File *f; int in; } me;
static pthread_key_t key;
static inline uint64_t mix(uint64_t h) { h *= 0x9E3779B97F4A7C15ull; return h ^ h >> 32; }
static size_t slot(void *id) { size_t i = mix((uintptr_t)id) & (FILES - 1); void *p; while ((p = atomic_load_explicit(&files[i].id, memory_order_acquire)) && p != id) i = (i + 1) & (FILES - 1); return i; }
static Tab *mk(size_t cap) { Tab *t = calloc(1, sizeof(Tab) + cap * 8); if (!t) abort(); t->cap = cap; return t; }
static int has(File *f, uint64_t h) {
  for (int k = 0; k < LEVELS; k++) { Tab *t = atomic_load_explicit(&f->t[k], memory_order_acquire); if (!t) return 0;
    uint64_t x; for (size_t i = h & (t->cap - 1); (x = atomic_load_explicit(&t->s[i], memory_order_relaxed)); i = (i + 1) & (t->cap - 1)) if (x == h) return 1; }
  return 0;
}
static void drop(File *f) { for (int k = 0; k < LEVELS; k++) free(atomic_exchange(&f->t[k], NULL)); for (int k = 0; k < 2; k++) { free(f->a[k]); f->a[k] = 0; f->n[k] = f->room[k] = 0; } }
// parts of Lean that come with Lean and Mathlib: their names cannot be deleted in gln
static int base(lean_object *m) {
  static const char *R[] = {"Init","Lean","Std","Lake","Mathlib","Batteries","Aesop","Qq","ProofWidgets","ImportGraph","LeanSearchClient","Plausible","Cache","Main",0};
  if (lean_is_scalar(m)) return 1;
  while (!lean_is_scalar(lean_ctor_get(m, 0))) m = lean_ctor_get(m, 0);
  if (lean_obj_tag(m) != 1) return 0;
  const char *s = lean_string_cstr(lean_ctor_get(m, 1)); for (int i = 0; R[i]; i++) if (!strcmp(s, R[i])) return 1;
  return 0;
}
static void put(File *f, uint64_t h) {   // under f->m
  Tab *t = f->t[f->top]; if (t->cnt * 2 > t->cap && f->top + 1 < LEVELS) { t = mk(t->cap * 4); atomic_store_explicit(&f->t[++f->top], t, memory_order_release); }
  size_t i = h & (t->cap - 1); while (t->s[i]) i = (i + 1) & (t->cap - 1);
  atomic_store_explicit(&t->s[i], h, memory_order_release); t->cnt++;
}
static void first(File *f, lean_object *env, lean_object *kenv, lean_object *n, int ns, uint64_t h) {   // asked for the first time in this file (or twice at the same moment)
  int mine; lean_object *s = 0;
  lean_object *hb = ask_hb(); lean_inc(n);   // what is done here must not count for Lean's own limit
  if (ns) { lean_inc(env); mine = !*f->mod || ask_ns(env, n); }   // while the imports are loaded the table of namespaces may not be there yet
  else { lean_inc(kenv); lean_object *m = ask_mod(kenv, n); mine = !base(m); lean_dec(m); }
  if (mine) { lean_inc(n); s = ask_str(n); }
  lean_dec(ask_sethb(hb));
  pthread_mutex_lock(&f->m);
  if (f->open && !has(f, h)) {
    if (s) { size_t l = lean_string_size(s); while (f->n[ns] + l > f->room[ns]) { f->room[ns] = f->room[ns] ? 2 * f->room[ns] : 8192; f->a[ns] = realloc(f->a[ns], f->room[ns]); if (!f->a[ns]) abort(); } memcpy(f->a[ns] + f->n[ns], lean_string_cstr(s), l); f->n[ns] += l; }
    put(f, h);
  }
  pthread_mutex_unlock(&f->m); if (s) lean_dec(s);
}
static int cmp(const void *a, const void *b) { return strcmp(*(char**)a, *(char**)b); }
static void out(File *f, const char *ext) {   // under f->m
  char p[4400], q[4400]; snprintf(q, sizeof q, "%s/%s%s", dir, f->mod, ext); snprintf(p, sizeof p, "%s.new", q);
  FILE *o = fopen(p, "w"); int bad = !o;
  for (int k = 0; o && k < 2; k++) {
    size_t c = 0; for (size_t i = 0; i < f->n[k]; i++) c += !f->a[k][i];
    char **v = malloc((c + 1) * sizeof *v); if (!v) abort(); size_t j = 0; for (size_t i = 0; i < f->n[k]; i += strlen(f->a[k] + i) + 1) v[j++] = f->a[k] + i;
    qsort(v, c, sizeof *v, cmp); if (k) fputc('\n', o); for (j = 0; j < c; j++) { fputs(v[j], o); fputc('\n', o); } free(v);
  }
  if (o) { bad |= ferror(o); bad |= fclose(o); } if (bad || rename(p, q)) fprintf(stderr, "asked: cannot write %s\n", q);
}
static int cmp8(const void *a, const void *b) { uint64_t x = *(uint64_t*)a, y = *(uint64_t*)b; return x < y ? -1 : x > y; }
static void asks(File *f) {   // under f->m
  char p[4400], q[4400]; snprintf(q, sizeof q, "%s/%s.asks", dir, f->mod); snprintf(p, sizeof p, "%s.new", q);
  size_t c = 7, j = 0; for (int k = 0; k <= f->top; k++) c += f->t[k]->cnt;
  uint64_t *v = malloc(c * 8 + 8), x; if (!v) abort(); if (holes != f->holes || f->calls < 2) { v[j++] = 0; fprintf(stderr, "asked: HOLE in the notes of %s\n", f->mod); } v[j++] = 1; v[j++] = 2; for (uint64_t k = 0; k < 4; k++) v[j++] = (k + 1) << 16 | (state >> 16 * k & 0xffff);
  for (int k = 0; k <= f->top; k++) for (size_t i = 0; i < f->t[k]->cap; i++) if ((x = f->t[k]->s[i]) && j < c) v[j++] = x;
  qsort(v, j, 8, cmp8); FILE *o = fopen(p, "w"); int bad = !o; if (o) { bad = fwrite(v, 8, j, o) != j; bad |= fclose(o); } free(v); if (bad || rename(p, q)) fprintf(stderr, "asked: cannot write %s\n", q);
}
static void open_(File *f, const char *mod) {   // under f->m
  drop(f); f->salt = mix(++nopen); f->top = 0; f->t[0] = mk(1 << 13); snprintf(f->mod, sizeof f->mod, "%s", mod); f->holes = holes; f->calls = 1; f->open = 1;
}
static File *early(void *id) {   // a question in an environment nobody has opened: before the first file it is kept, later it is a hole
  File *f = 0; pthread_mutex_lock(&lock); size_t i = slot(id);
  if (files[i].id) f = files[i].f;
  else if (!nbegun && npre < 16) { pre[npre++] = f = calloc(1, sizeof *f); if (!f) abort(); pthread_mutex_init(&f->m, 0); f->id = id; open_(f, ""); atomic_store(&files[i].f, f); atomic_store_explicit(&files[i].id, id, memory_order_release); }
  pthread_mutex_unlock(&lock); return f;
}
static void others(File *f) {   // under f->m. `lean` alone: what was asked in another environment on the way to this one is this file's too. In the worker such an environment is that of Mathlib alone.
  extern char *program_invocation_short_name; int alone = !strcmp(program_invocation_short_name, "lean");
  for (unsigned i = 0; i < npre; i++) { File *g = pre[i]; if (g == f || !g->open) continue; pthread_mutex_lock(&g->m); size_t c = 0;
    for (int k = 0; k <= g->top; k++) for (size_t j = 0; j < g->t[k]->cap; j++) { uint64_t h = g->t[k]->s[j]; if (h) { c++; if (alone && !has(f, h)) put(f, h); } }
    if (say) fprintf(stderr, "asked: early %zu questions in another environment, %s\n", c, alone ? "noted" : "of Mathlib alone"); g->open = 0; drop(g); pthread_mutex_unlock(&g->m); }
}
static void begin(lean_object *kenv, lean_object *n) {
  void *id = lean_ctor_get(kenv, 2); lean_inc(n); lean_object *s = ask_str(n);
  pthread_mutex_lock(&lock); size_t i = slot(id); File *f = files[i].f;
  if (f) { pthread_mutex_lock(&f->m); int on = f->open && (!*f->mod || !strcmp(f->mod, lean_string_cstr(s)));   // goes on: opened before its imports were loaded
    f->calls += on; if (on && !*f->mod) { snprintf(f->mod, sizeof f->mod, "%s", lean_string_cstr(s)); nbegun++; others(f); } pthread_mutex_unlock(&f->m); if (on) { pthread_mutex_unlock(&lock); lean_dec(s); return; } }
  if (!f) { f = calloc(1, sizeof *f); if (!f || ++nbegun > FILES / 2) abort(); pthread_mutex_init(&f->m, 0); f->id = id; }
  pthread_mutex_lock(&f->m); for (unsigned k = 0; k < 32; k++) if (late[k] == f) late[k] = 0;
  open_(f, lean_string_cstr(s)); if (nbegun == 1) others(f); pthread_mutex_unlock(&f->m);
  atomic_store(&files[i].f, f); atomic_store_explicit(&files[i].id, id, memory_order_release); pthread_mutex_unlock(&lock); lean_dec(s);
}
static void written(lean_object *kenv) {   // no table, or the table of another file (two files with one `const2ModIdx`): no notes, and it says so
  size_t i = slot(lean_ctor_get(kenv, 2)); File *f = files[i].f; lean_inc(kenv); lean_object *n = ask_main(kenv), *s = (lean_inc(n), ask_str(n)); const char *mod = lean_string_cstr(s);
  int o = 0; if (f) { pthread_mutex_lock(&f->m); o = f->open && !strcmp(f->mod, mod); if (o) { asks(f); out(f, ".asked"); } f->open = 0; pthread_mutex_unlock(&f->m); }
  if (!o) fprintf(stderr, "asked: NO NOTES for %s\n", mod);
  lean_dec(s); lean_dec(n);
  if (o) { pthread_mutex_lock(&lock); File *g = late[nlate % 32]; late[nlate++ % 32] = f; if (say) fprintf(stderr, "asked: %s: %lu holes, %lu after the end, %lu roots so far\n", mod, (unsigned long)holes, (unsigned long)nobody, (unsigned long)roots); if (g && g != f) { pthread_mutex_lock(&g->m); if (!g->open) drop(g); pthread_mutex_unlock(&g->m); } pthread_mutex_unlock(&lock); }   // a straggler may still be reading: its table goes 32 files later
}
// a name made by a macro or by the compiler (it has a part `_@`): not noted; `reuse` counts every such name that a file declares as asked for by all files above
static int hidden(lean_object *n) { for (; !lean_is_scalar(n); n = lean_ctor_get(n, 0)) if (lean_obj_tag(n) == 1 && !strcmp(lean_string_cstr(lean_ctor_get(n, 1)), "_@")) return 1; return 0; }
static inline uint64_t pair(uint64_t a, uint64_t b) { return mix(mix(a) ^ b); }   // as in facts.rs
static inline uint64_t hash(lean_object *n) { return lean_is_scalar(n) ? 1723 : lean_ctor_get_uint64(n, 2 * sizeof(void*)); }
static File *file(void *id) {   // the open file of this environment; none: counted
  if (me.id != id || !me.f->open) { size_t i = slot(id); File *f = files[i].f; if (!f && !(f = early(id))) { holes++; return 0; } if (!f->open) { nobody++; return 0; } me.id = id; me.f = f; }
  return me.f;
}
static int seen(File *f, uint64_t h) {   // by this thread, in this opening of the file
  if (!me.c) { me.c = calloc(CACHE, 8); if (!me.c) abort(); pthread_setspecific(key, me.c); }
  uint64_t x = h ^ f->salt, *p = me.c + (h & (CACHE - 1)); if (*p == x) return 1; *p = x; return 0;
}
static void note(File *f, uint64_t h) { h += !h; if (seen(f, h) || has(f, h)) return; pthread_mutex_lock(&f->m); if (f->open && !has(f, h)) put(f, h); pthread_mutex_unlock(&f->m); }   // a key without a name
// d, r: the fourth and the sixth argument
__attribute__((visibility("hidden"))) void rec(lean_object *a, lean_object *b, lean_object *c, uint64_t how, lean_object *d, lean_object *r) {
  if (me.in) return;
  if (how == TABLE) {   // getDeclCore?(purity, env, table, name): the table says its own name
    File *f = file(lean_ctor_get(lean_ctor_get(lean_ctor_get(b, 0), 0), 2)); if (f) note(f, pair(hash(lean_ctor_get(c, 1)), hash(d))); return;
  }
  if (how == STATE) {   // getCustomEliminator?(.., state of CoreM): the table is asked next, by this thread, in this environment
    lean_object *s = lean_to_ref(r)->m_value; me.id = 0; me.f = 0; if (!s) return; void *id = lean_ctor_get(lean_ctor_get(lean_ctor_get(lean_ctor_get(s, 0), 0), 0), 2); if (!file(id)) me.f = files[slot(id)].f; return;
  }
  if (how == ELIM) {   // find?(table, (induction, names of the types))
    File *f = me.f; if (!f) { holes += nbegun > 0; return; } lean_object *v = lean_ctor_get(b, 1); uint64_t h = pair(ELIM, lean_unbox(lean_ctor_get(b, 0)));
    for (size_t i = 0; i < lean_array_size(v); i++) h = pair(h, hash(lean_array_get_core(v, i))); note(f, h); return;
  }
  int more = how >> 9;
  if (how == ROOT) {   // no environment at hand: the file this thread asked last; the head of the term has just been looked at in it
    File *f = me.f; if (!f) { holes += nbegun > 0; return; } if (!f->open || lean_is_scalar(b) || lean_obj_tag(b) != 4) return; lean_object *n = lean_ctor_get(b, 0); if (lean_is_scalar(n)) return;
    uint64_t h = mix(lean_ctor_get_uint64(n, 2 * sizeof(void*)) << 1); h += !h; if (has(f, h)) return;
    roots++; if (say) fprintf(stderr, "asked: root %s\n", lean_string_cstr(ask_str((lean_inc(n), n)))); pthread_mutex_lock(&f->m); if (f->open && !has(f, h)) put(f, h); pthread_mutex_unlock(&f->m); return;
  }
  lean_object *env = how == KEY ? b : a, *n = how == KEY ? c : b, *kenv = how & 256 ? env : lean_ctor_get(lean_ctor_get(env, 0), 0); how &= 255;
  if (how >= BEGIN) { me.in = 1; if (how == BEGIN) begin(kenv, n); else written(kenv); me.in = 0; me.id = 0; return; }
  if (lean_is_scalar(n)) return;
  void *id = lean_ctor_get(kenv, 2);
  File *f = file(id); if (!f) return; uint64_t h = mix(lean_ctor_get_uint64(n, 2 * sizeof(void*)) << 1 | (how == SPACE)); h += !h;
  if (seen(f, h) || has(f, h) || hidden(n)) return;
  if (more) { mores++; if (say) fprintf(stderr, "asked: more %s\n", lean_string_cstr(ask_str((lean_inc(n), n)))); }
  me.in = 1; first(f, env, kenv, n, how == SPACE, h); me.in = 0;
}
static struct { const char *s; int len; int how; } T[] = {   // len: whole instructions at the entry, at least 5 bytes, none relative to its place
  {"lean_environment_find",5,NAME|256},{"l_Lean_Environment_containsOnBranch",5,NAME},{"l_Lean_Environment_findAsync_x3f",5,NAME},{"l_Lean_Environment_findConstVal_x3f",5,NAME},{"l_Lean_Environment_find_x3f",5,NAME},
  {"l_Lean_Environment_findTask",5,NAME},{"l_Lean_Environment_getModuleIdxFor_x3f",6,NAME},{"l_Lean_getStructureInfo_x3f",6,NAME},{"l_Lean_Environment_isNamespace",6,SPACE},
  {"l_Lean_KeyedDeclsAttribute_getEntries___redArg",6,KEY},// maps from a name (or, ROOT, the head of a pattern of simp lemmas and instances) that hold what the attributes of the files above say: most of these names are asked for in one of the ways above too, not all
  {"l_Lean_isClass",7,NAME|MORE},{"l_Lean_getAliases",5,NAME|MORE},{"l_Lean_isProtected",6,NAME|MORE},{"l_Lean_getReducibilityStatusCore",5,NAME|MORE},{"l_Lean_Environment_registerNamespace",5,SPACE|MORE},
  {"l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0___redArg",0,ROOT},
  // the two tables with keys of their own; their only readers for other files (Reuse.lean, `TablesReadHere`)
  {"l_Lean_Compiler_LCNF_getDeclCore_x3f",0,TABLE},{"l_Lean_Meta_getCustomEliminator_x3f",0,STATE},{"l_Lean_SMap_find_x3f___at___00Lean_Meta_getCustomEliminator_x3f_spec__1___redArg",0,ELIM},
  {"l_Lean_Environment_setMainModule",5,BEGIN},{"l_Lean_writeModule",5,WRITE}};
static const uint8_t PUSH[] = {0x55,0x53,0x50,0x51,0x52,0x56,0x57};
static int whole(const uint8_t *f, int len) {   // pushes, moves between registers, one compare of a byte; they end where len says
  int i = 0; while (i < len) { if (f[i] == 0x41 && f[i+1] >= 0x50 && f[i+1] <= 0x57) i += 2; else if (memchr(PUSH, f[i], sizeof PUSH)) i++; else if (f[i] >= 0x48 && f[i] <= 0x4F && f[i+1] == 0x89 && f[i+2] >= 0xC0) i += 3; else if ((f[i] == 0x89 || f[i] == 0x31) && f[i+1] >= 0xC0) i += 2; else if (f[i] == 0x80 && f[i+1] == 0x7F) i += 4; else return 0; } return i == len; }
__attribute__((constructor)) static void init(void) {
  dir = getenv("ASKED"); if (!dir || !*dir) return; red = getenv("ASKED_RED") != 0; say = getenv("ASKED_SAY") != 0; state = getenv("ASKED_STATE") ? strtoull(getenv("ASKED_STATE"), 0, 16) : 0;
  uint8_t *f0 = dlsym(RTLD_DEFAULT, T[0].s), *m = MAP_FAILED; if (!f0) { dir = 0; return; }   // another program
  pthread_key_create(&key, free);
  for (intptr_t d = 1 << 20; d < 0x60000000 && m == MAP_FAILED; d += 1 << 20) m = mmap((void*)(((uintptr_t)f0 & ~4095ul) - d - 0x4000000), 4096, 7, MAP_PRIVATE|MAP_ANONYMOUS|MAP_FIXED_NOREPLACE, -1, 0);
  if (m == MAP_FAILED) { fprintf(stderr, "asked: no room for the hooks\n"); _exit(9); }
  uint8_t *p = m;
  for (size_t k = 0; k < sizeof T / sizeof *T; k++) {
    uint8_t *f = dlsym(RTLD_DEFAULT, T[k].s); if (f && !T[k].len) for (int n = 5; n < 12 && !T[k].len; n++) if (whole(f, n)) T[k].len = n;
    if (!f || !whole(f, T[k].len)) { fprintf(stderr, "asked: %s is missing or begins otherwise: another Lean?\n", T[k].s); _exit(9); }
    uint8_t *q = p;
    static const uint8_t a[] = {0x57,0x56,0x52,0x51,0x41,0x50,0x41,0x51,0x50, 0x49,0x89,0xC8, 0xB9};   // push rdi rsi rdx rcx r8 r9 rax (7: aligned); mov r8,rcx (the 4th argument; the 6th stays in r9); mov ecx,how
    memcpy(p, a, sizeof a); p += sizeof a; uint32_t how = T[k].how; memcpy(p, &how, 4); p += 4;
    *p++ = 0x48; *p++ = 0xB8; void *r = (void*)rec; memcpy(p, &r, 8); p += 8; *p++ = 0xFF; *p++ = 0xD0;   // mov rax,rec; call rax
    static const uint8_t b[] = {0x58,0x41,0x59,0x41,0x58,0x59,0x5A,0x5E,0x5F}; memcpy(p, b, sizeof b); p += sizeof b;
    memcpy(p, f, T[k].len); p += T[k].len;
    *p++ = 0xE9; int32_t d = (int32_t)((f + T[k].len) - (p + 4)); memcpy(p, &d, 4); p += 4;
    uint8_t *pg = (uint8_t*)((uintptr_t)f & ~4095ul); if (mprotect(pg, 8192, 7)) { perror("asked: mprotect"); _exit(9); }
    f[0] = 0xE9; d = (int32_t)(q - (f + 5)); memcpy(f + 1, &d, 4); for (int i = 5; i < T[k].len; i++) f[i] = 0x90;
    mprotect(pg, 8192, 5);
  }
}
__attribute__((destructor)) static void end(void) {
  if (!dir || !red) return;
  for (size_t i = 0; i < FILES; i++) { File *f = files[i].f; if (f) { pthread_mutex_lock(&f->m); if (f->open) out(f, ".asked-red"); f->open = 0; pthread_mutex_unlock(&f->m); } }
}
