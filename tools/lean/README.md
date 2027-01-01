# Lean tools: compiler
## Faster compiles with a patched Lean
Lean 4.34.1 with 22 changes to its C++ that Lean's own developers made later (all are on its `master`), for shorter compiles of large projects. **No result counts until the official Lean 4.34.1 has built everything.** The patched one is for work in between. It counts fewer heartbeats in places, so a proof can pass here and stop at the limit there.
Processor time saved, each on its own sample of files of one large project (never all of it):

| setting | saved | files compiled |
|---|---|---|
| this patched Lean | 5.1% against the release; 7 to 10% against our own unpatched build (other sample) | 20, 2 rounds; 16 |
| `-DElab.async=false` (no patch; helper lemmas get other names) | 6 to 9% | 8, 2 rounds |
| `MIMALLOC_PURGE_DELAY=-1` (no patch; freed memory is kept, about 10% more) | 1 to 4% | 8 to 16 |
| the three together | 21% and 27% (two tests) | 30, 2 rounds each |
| instance memory on top of the three (below) | 16% | 30, 2 rounds |
| all four | about 39% | 30, 2 rounds, an earlier version of the memory |

## The changes
All in [leanprover/lean4](https://github.com/leanprover/lean4), Apache License 2.0; several were written with Claude, as their commits say.

| change | title | author | what it does |
|---|---|---|---|
| [#15493](https://github.com/leanprover/lean4/pull/15493) | make variable access in IR interpreter branch free | Henrik Böving | interpreter reads a variable without a branch (frame sizes counted by us) |
| [#15520](https://github.com/leanprover/lean4/pull/15520) | return a pointer into the ir cache | Henrik Böving | interpreter does not copy cache entries |
| [#15929](https://github.com/leanprover/lean4/pull/15929) | template the kernel's `replace` on its callback | Leonardo de Moura | kernel: term rewriting compiled for each use |
| [#15930](https://github.com/leanprover/lean4/pull/15930) | use open-addressing caches in the kernel's expression traversals | Leonardo de Moura | kernel: faster hash tables |
| [#15933](https://github.com/leanprover/lean4/pull/15933) | read `has_univ_param` and `get_loose_bvar_range` from the stored `Expr.data` | Leonardo de Moura | reads two facts from the term's header |
| [#16148](https://github.com/leanprover/lean4/pull/16148) | add a pointer-keyed cache in front of the interpreter's symbol cache | Leonardo de Moura | interpreter finds a function faster |
| [#16153](https://github.com/leanprover/lean4/pull/16153) | evaluate `USize`, `UInt64` and `Array.uget`/`uset` primitives in place in the interpreter | Leonardo de Moura | number and array steps without a call |
| [#13254](https://github.com/leanprover/lean4/pull/13254) | skip mutex in `deactivate_task` for finished tasks | Sebastian Ullrich, with Henrik Böving | finished tasks freed without a lock |
| [#16790](https://github.com/leanprover/lean4/pull/16790) | cache only the first term of each kernel `whnf_core` reduction chain | Joachim Breitner | kernel stores less when reducing |
| [#17036](https://github.com/leanprover/lean4/pull/17036) | cache the result of projection steps in the kernel `whnf_core` cache | Leonardo de Moura | repairs a slowdown of #16790 |
| [#17068](https://github.com/leanprover/lean4/pull/17068) | look up every term in the kernel `whnf_core` cache | Leonardo de Moura | the same, second repair |
| [#17085](https://github.com/leanprover/lean4/pull/17085) | use lean_free_small_object more aggressively | Henrik Böving | frees small objects directly |
| [#17397](https://github.com/leanprover/lean4/pull/17397) | use a flat array for small expression replacement caches | Leonardo de Moura | small caches need no hash table |
| [#17495](https://github.com/leanprover/lean4/pull/17495) | borrow universe substitution lists during level traversal | Leonardo de Moura | kernel copies fewer lists |
| [#17496](https://github.com/leanprover/lean4/pull/17496) | borrow the function name in interpreter frames | Leonardo de Moura | interpreter copies fewer names |
| [#17497](https://github.com/leanprover/lean4/pull/17497) | check tail position before comparing function names in the interpreter | Leonardo de Moura | cheaper test first |
| [#17485](https://github.com/leanprover/lean4/pull/17485) | inline short-string compare in `lean_string_eq_cold` | Sebastian Ullrich | inline comparison of short strings |
| [#17533](https://github.com/leanprover/lean4/pull/17533) | specialize constructor deletion for two object fields | Leonardo de Moura | faster freeing of two-field objects |
| [#17534](https://github.com/leanprover/lean4/pull/17534) | reuse interpreter stack slots across calls | Leonardo de Moura | interpreter reuses its stack |
| [#17620](https://github.com/leanprover/lean4/pull/17620) | skip identity universe substitutions in the kernel | Leonardo de Moura | kernel skips substitutions that change nothing |
| [#17621](https://github.com/leanprover/lean4/pull/17621) | reuse cached types of checked terms in the kernel | Leonardo de Moura | kernel reuses a type it has checked |
| [#17622](https://github.com/leanprover/lean4/pull/17622) | skip `whnf_core` cache lookups for stuck applications in the kernel | Leonardo de Moura | kernel skips a useless look-up |
Ours, in `fix.py`: #15493 needs two numbers from a part written in Lean, so we count them in C++. #17534 is cut free of #16467, which is not taken.
The C++ of #15928 (Leonardo de Moura) is applied so that later changes fit, then taken out: it needs a part written in Lean. #14954 and #17538 are left out: the release's libraries would not link.

## Instance memory
[`../builder/Memo.lean`](../builder/Memo.lean) keeps the answers of instance searches from one declaration to the next, after ideas of Sebastian Ullrich (lean4 #14316, #14369) and Leonardo de Moura (#15889).
It is not a change to Lean but part of the builder's worker, and off by default (`MEMO=1`). On 30 files no question that Lean asked was lost and 6,533 answers searched again were all the same; 5 files differ in bytes, only in internal numbers of names. With `MEMO_WATCH=128` one answer in 128 is searched again during a run.

## Build it
x86-64 Linux with `nix`. From the folder above, with a new work folder `$W` outside `/tmp`:

    nix build .#lean -o "$W/release"                     # the official Lean 4.34.1
    git clone --filter=blob:none https://github.com/leanprover/lean4 "$W/lean4"
    lean/fetch.sh "$W/lean4" "$W/deps"                   # compiler and headers; sha256 or Lean's own flake.lock
    lean/apply.sh "$W/lean4" "$W/src"                    # the changes, by commit hash (set.txt)
    lean/build.sh "$W/src" "$W/release" "$W/deps" "$W/patched"
    LEAN="$W/patched/bin/lean" ASYNC=0 MIMALLOC_PURGE_DELAY=-1 ...   # then builder/build.py as usual

Only the C++ is compiled (under a minute on 8 cores); the parts written in Lean are the release's. The last line has not been run as written here; the others have.
### Still faster: laid out by counts
Two known methods put the machine code in the order real files use it. They change no step of the program. Together they saved about 10% more processor time (41 files, 18 to 20 at once), and all results had the same bytes; nearly all of it comes from BOLT.
- [BOLT](https://github.com/llvm/llvm-project/tree/main/bolt), part of [LLVM](https://github.com/llvm/llvm-project) (Apache License 2.0 with LLVM exceptions; first made at Facebook: [paper by Maksim Panchenko, Rafael Auler, Bill Nell and Guilherme Ottoni](https://arxiv.org/abs/1807.06735)), reorders the finished library, the parts written in Lean too.
- [Profile-guided optimization](https://clang.llvm.org/docs/UsersManual.html#profile-guided-optimization) of clang, also LLVM: the C++ is compiled again with the counts.

`$TRAIN` is a command that compiles 10 to 20 typical files of your project with the Lean in `$LEAN` (it is set for you), such as `cd /my/project && for f in A.lean B.lean; do lake env "$LEAN" $f; done`. About 10 minutes in all:

    for s in gen ins opt; do TRAIN="..." lean/profile.sh $s "$W/src" "$W/release" "$W/deps" "$W/profile"; done
    LEAN="$W/profile/out/bin/lean" ...                   # instead of $W/patched

After a change of the C++ or of Lean, all three again. In one test loop the interpreter ran out of stack about 12% earlier than without this.

The compiler from `fetch.sh` expects the usual Linux loader in `/lib64`. The path of `$W/src` is written into the library.
