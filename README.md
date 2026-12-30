This is a modified version of [constantterm/gln](https://github.com/constantterm/gln), starting from commit `9924a353b` (29 December 2026, tag `original`).

The aim is to make the proof smaller and easier to read without changing its main theorems in `Challenge.lean`: unused and repeated declarations are removed, and results that [Mathlib](https://mathlib.org/), [TauCeti](https://taucetiproject.org/) or other libraries already have are cited from there.

Since building the thing is quite compute heavy (see https://math.mit.edu/%7Edrew/gln/ for more details), I currently don't plan to merge potential contributions, sorry! I treat this repo mostly as test bed for a static analysis tool I am currently working on (not yet published, but planning to).

Like the original, it is licensed under the Apache License 2.0; see [`LICENSE`](LICENSE).

Parts of this repository correspond to earlier published work, among it Anthropic's [Fermat's Last Theorem in Lean 4](https://github.com/anthropics/fermats-last-theorem) and, through it, the FLT project and Mathlib; see [`NOTICE`](NOTICE) and [`ATTRIBUTION.md`](ATTRIBUTION.md).

The original readme is below:

----

12/25/66–12/25/26,\
anonymous,\
Langlands reciprocity, Ramanujan, Selberg, etc. for $\mathrm{GL}_n$ over number fields, algebraicity of $\lambda = 1/4$ Maass forms, grand Riemann, Riemann and automorphy for motives, Fontaine–Mazur for abelian varieties, etc. may be found in [`Challenge.lean`](Challenge.lean). Eclectic fun, too: cusp forms as covers, and play with anabelian reciprocity.
