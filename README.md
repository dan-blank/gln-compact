This is a modified version of [constantterm/gln](https://github.com/constantterm/gln), starting from commit `9924a353b` (29 December 2026, tag `original`).

The aim is to make the proof smaller and easier to read without changing its main theorems in `Challenge.lean`: unused and repeated declarations are removed, and results that [Mathlib](https://mathlib.org/), [TauCeti](https://taucetiproject.org/) or other libraries already have are cited from there.

Since building the thing is quite compute heavy (see https://math.mit.edu/%7Edrew/gln/ for more details), I currently don't plan to merge potential contributions, sorry! I treat this repo mostly as test bed for a static analysis tool I am currently working on (not yet published, but planning to).

Like the original, it is licensed under the Apache License 2.0; see [`LICENSE`](LICENSE).

Parts of this repository correspond to earlier published work, among it Anthropic's [Fermat's Last Theorem in Lean 4](https://github.com/anthropics/fermats-last-theorem) and, through it, the FLT project and Mathlib; see [`NOTICE`](NOTICE) and [`ATTRIBUTION.md`](ATTRIBUTION.md).

<!-- progress: start (this part is written by a script) -->

## Progress

| Folder | Code lines before | now (percentage) | Theorems before | now (percentage) | Compiled | Steps done |
|:--|--:|--:|--:|--:|:--|:--|
| **all** | 16,369,609 | 16,361,629 (-0.05%) | 1,199,619 | 1,199,619 |  |  |
| AbcConjecture | 615,215 | 615,215 | 45,644 | 45,644 |  |  |
| AbelianVarieties | 355,115 | 354,702 (-0.1%) | 25,262 | 25,262 |  |  |
| &nbsp;&nbsp;└ IsogenyEstimate | 43,350 | 42,937 (-1.0%) | 2,469 | 2,469 | 4.34.1 | clear fixes |
| &nbsp;&nbsp;└ the rest | 311,765 | 311,765 | 22,793 | 22,793 |  |  |
| AlgebraicGeometry | 880,912 | 873,309 (-0.9%) | 49,292 | 49,292 |  |  |
| &nbsp;&nbsp;└ CurvesAndAbelianSchemes | 736,644 | 729,041 (-1.0%) | 41,493 | 41,493 | 4.34.1 | clear fixes |
| &nbsp;&nbsp;└ the rest | 144,268 | 144,268 | 7,799 | 7,799 |  |  |
| AnabelianGeometry | 3,822,743 | 3,822,822 (+0.002%) | 207,082 | 207,082 |  |  |
| &nbsp;&nbsp;└ HilbertianFields | 6,364 | 6,443 (+1.2%) | 430 | 430 | 4.34.1 | clear fixes, `simp only` |
| &nbsp;&nbsp;└ the rest | 3,816,379 | 3,816,379 | 206,652 | 206,652 |  |  |
| ArtinConjecture | 2,528,959 | 2,528,959 | 185,133 | 185,133 |  |  |
| AutomorphicForms | 598,537 | 598,537 | 46,149 | 46,149 |  |  |
| ForMathlib | 88,863 | 88,863 | 9,424 | 9,424 |  |  |
| &nbsp;&nbsp;└ Compatibility | 3,461 | 3,461 | 1,409 | 1,409 |  | clear fixes (in part) |
| &nbsp;&nbsp;└ the rest | 85,402 | 85,402 | 8,015 | 8,015 |  |  |
| Functoriality | 2,455,518 | 2,455,518 | 173,567 | 173,567 |  |  |
| GaussianModel | 2,914,985 | 2,914,942 (-0.001%) | 305,730 | 305,730 |  | clear fixes (in part) |
| Motives | 154,375 | 154,375 | 12,631 | 12,631 |  |  |
| PCurvature | 60,797 | 60,797 | 5,987 | 5,987 |  |  |
| PadicHodgeTheory | 31,398 | 31,398 | 2,499 | 2,499 |  |  |
| Reciprocity | 1,509,894 | 1,509,894 | 109,144 | 109,144 |  |  |
| Results | 167,509 | 167,509 | 12,750 | 12,750 |  |  |
| ZilberPink | 158,620 | 158,620 | 8,877 | 8,877 |  |  |
| Challenge.lean | 26,169 | 26,169 | 448 | 448 |  |  |

Code lines: lines with more on them than spaces and comments. Left out: comment lines (7, in the original 1) and blank lines (1,832,537, in the original 1,832,537). Theorems: declarations that start with `theorem` or `lemma`, private ones too; no `example`.

Compiled: the version of Lean with which all files of the folder compile after the changes. Empty: not recorded for the folder as a whole; steps there are marked "in part".

Steps: clear fixes (deprecated names, unused `simp` arguments, tactics without effect, imports not needed, and the like); `simp only` (`simp` calls name the lemmas they use).

<details>
<summary>History of each block</summary>

**[AbelianVarieties/IsogenyEstimate](https://github.com/dan-blank/gln-compact/commits/main/AbelianVarieties/IsogenyEstimate)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-30 | clear fixes, 865 edits | 43,350 → 42,937 (-1.0%) | 2,469 → 2,469 |

**[AlgebraicGeometry/CurvesAndAbelianSchemes](https://github.com/dan-blank/gln-compact/commits/main/AlgebraicGeometry/CurvesAndAbelianSchemes)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-30 | clear fixes, 25,627 edits | 736,644 → 729,041 (-1.0%) | 41,493 → 41,493 |

**[AnabelianGeometry/HilbertianFields](https://github.com/dan-blank/gln-compact/commits/main/AnabelianGeometry/HilbertianFields)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-30 | clear fixes, 35 edits | 6,364 → 6,360 (-0.1%) | 430 → 430 |
| 2026-12-30 | `simp only`, 176 calls | 6,360 → 6,443 (+1.3%) | 430 → 430 |

**[ForMathlib/Compatibility](https://github.com/dan-blank/gln-compact/commits/main/ForMathlib/Compatibility)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-30 | clear fixes, 295 edits | 3,461 → 3,461 | 1,409 → 1,409 |

**[GaussianModel](https://github.com/dan-blank/gln-compact/commits/main/GaussianModel)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-30 | clear fixes, 43 edits | 2,914,985 → 2,914,942 (-0.001%) | 305,730 → 305,730 |

The `simp only` steps make the text longer on purpose, by 83 lines so far: a call that names its lemmas is more stable when a library changes, and shows what the step rests on.

</details>

<!-- progress: end -->

The original readme is below:

----

12/25/66–12/25/26,\
anonymous,\
Langlands reciprocity, Ramanujan, Selberg, etc. for $\mathrm{GL}_n$ over number fields, algebraicity of $\lambda = 1/4$ Maass forms, grand Riemann, Riemann and automorphy for motives, Fontaine–Mazur for abelian varieties, etc. may be found in [`Challenge.lean`](Challenge.lean). Eclectic fun, too: cusp forms as covers, and play with anabelian reciprocity.
