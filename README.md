This is a modified version of [constantterm/gln](https://github.com/constantterm/gln), starting from commit `9924a353b` (29 December 2026, tag `original`).

The aim is to make the proof smaller and easier to read without changing its main theorems in `Challenge.lean`: unused and repeated declarations are removed, and results that [Mathlib](https://mathlib.org/), [TauCeti](https://taucetiproject.org/) or other libraries already have are cited from there.

Since building the thing is quite compute heavy (see https://math.mit.edu/%7Edrew/gln/ for more details), I currently don't plan to merge potential contributions, sorry! I treat this repo mostly as test bed for a static analysis tool I am currently working on (not yet published, but planning to).

Like the original, it is licensed under the Apache License 2.0; see [`LICENSE`](LICENSE).

Parts of this repository correspond to earlier published work, among it Anthropic's [Fermat's Last Theorem in Lean 4](https://github.com/anthropics/fermats-last-theorem) and, through it, the FLT project and Mathlib; see [`NOTICE`](NOTICE) and [`ATTRIBUTION.md`](ATTRIBUTION.md).

The changes in this repo are produced using static analysis and LLMs.

<!-- progress: start (this part is written by a script) -->

## Progress

So far 921,868 code lines fewer $`\color{green}{\text{(−5.6\%)}}`$ than in the original, and 44,766 theorems fewer $`\color{green}{\text{(−3.7\%)}}`$. Worked on: 8 of 15 folders.

| Folder | Code lines<br>before | <br>now (%) | Theorems<br>before | <br>now (%) |
|:--|--:|--:|--:|--:|
| **All** | 16,369,609 | 15,447,741 $`\color{green}{\text{(−5.6\%)}}`$ | 1,199,619 | 1,154,853 $`\color{green}{\text{(−3.7\%)}}`$ |
| [AbcConjecture](https://github.com/dan-blank/gln-compact/tree/main/AbcConjecture) | 615,215 | 482,915 $`\color{green}{\text{(−21.5\%)}}`$ | 45,644 | 39,075 $`\color{green}{\text{(−14.4\%)}}`$ |
| &nbsp;&nbsp;└&nbsp;[NumberFields](https://github.com/dan-blank/gln-compact/tree/main/AbcConjecture/NumberFields) | 378,702 | 246,402 $`\color{green}{\text{(−34.9\%)}}`$ | 20,000 | 13,431 $`\color{green}{\text{(−32.8\%)}}`$ |
| &nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;└&nbsp;[ThetaHeights](https://github.com/dan-blank/gln-compact/tree/main/AbcConjecture/NumberFields/ThetaHeights)&nbsp;✓ | 88,421 | 33,899 $`\color{green}{\text{(−61.7\%)}}`$ | 4,196 | 1,655 $`\color{green}{\text{(−60.6\%)}}`$ |
| &nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;└&nbsp;the&nbsp;rest | 290,281 | 212,503 $`\color{green}{\text{(−26.8\%)}}`$ | 15,804 | 11,776 $`\color{green}{\text{(−25.5\%)}}`$ |
| &nbsp;&nbsp;└&nbsp;the&nbsp;rest | 236,513 | same | 25,644 | same |
| [AbelianVarieties](https://github.com/dan-blank/gln-compact/tree/main/AbelianVarieties) | 355,115 | 309,580 $`\color{green}{\text{(−12.8\%)}}`$ | 25,262 | 22,656 $`\color{green}{\text{(−10.3\%)}}`$ |
| &nbsp;&nbsp;└&nbsp;[IsogenyEstimate](https://github.com/dan-blank/gln-compact/tree/main/AbelianVarieties/IsogenyEstimate)&nbsp;✓ | 43,350 | 9,042 $`\color{green}{\text{(−79.1\%)}}`$ | 2,469 | 501 $`\color{green}{\text{(−79.7\%)}}`$ |
| &nbsp;&nbsp;└&nbsp;[MumfordTate](https://github.com/dan-blank/gln-compact/tree/main/AbelianVarieties/MumfordTate) | 114,608 | 108,289 $`\color{green}{\text{(−5.5\%)}}`$ | 5,905 | 5,547 $`\color{green}{\text{(−6.1\%)}}`$ |
| &nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;└&nbsp;[ThetaModels](https://github.com/dan-blank/gln-compact/tree/main/AbelianVarieties/MumfordTate/ThetaModels) | 26,038 | 19,719 $`\color{green}{\text{(−24.3\%)}}`$ | 1,232 | 874 $`\color{green}{\text{(−29.1\%)}}`$ |
| &nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;└&nbsp;the&nbsp;rest | 88,570 | same | 4,673 | same |
| &nbsp;&nbsp;└&nbsp;the&nbsp;rest | 197,157 | 192,249 $`\color{green}{\text{(−2.5\%)}}`$ | 16,888 | 16,608 $`\color{green}{\text{(−1.7\%)}}`$ |
| [AlgebraicGeometry](https://github.com/dan-blank/gln-compact/tree/main/AlgebraicGeometry) | 880,912 | 816,622 $`\color{green}{\text{(−7.3\%)}}`$ | 49,292 | 43,768 $`\color{green}{\text{(−11.2\%)}}`$ |
| &nbsp;&nbsp;└&nbsp;[CurvesAndAbelianSchemes](https://github.com/dan-blank/gln-compact/tree/main/AlgebraicGeometry/CurvesAndAbelianSchemes)&nbsp;✓ | 736,644 | 672,354 $`\color{green}{\text{(−8.7\%)}}`$ | 41,493 | 35,969 $`\color{green}{\text{(−13.3\%)}}`$ |
| &nbsp;&nbsp;└&nbsp;the&nbsp;rest | 144,268 | same | 7,799 | same |
| [AnabelianGeometry](https://github.com/dan-blank/gln-compact/tree/main/AnabelianGeometry) | 3,822,743 | 3,164,444 $`\color{green}{\text{(−17.2\%)}}`$ | 207,082 | 178,125 $`\color{green}{\text{(−14.0\%)}}`$ |
| &nbsp;&nbsp;└&nbsp;[Foundations](https://github.com/dan-blank/gln-compact/tree/main/AnabelianGeometry/Foundations) | 1,196,703 | 546,464 $`\color{green}{\text{(−54.3\%)}}`$ | 55,659 | 27,478 $`\color{green}{\text{(−50.6\%)}}`$ |
| &nbsp;&nbsp;└&nbsp;[HilbertianFields](https://github.com/dan-blank/gln-compact/tree/main/AnabelianGeometry/HilbertianFields)&nbsp;✓ | 6,364 | 2,735 $`\color{green}{\text{(−57.0\%)}}`$ | 430 | 164 $`\color{green}{\text{(−61.9\%)}}`$ |
| &nbsp;&nbsp;└&nbsp;the&nbsp;rest | 2,619,676 | 2,615,245 $`\color{green}{\text{(−0.2\%)}}`$ | 150,993 | 150,483 $`\color{green}{\text{(−0.3\%)}}`$ |
| [ArtinConjecture](https://github.com/dan-blank/gln-compact/tree/main/ArtinConjecture) | 2,528,959 | 2,528,570 $`\color{green}{\text{(−0.02\%)}}`$ | 185,133 | 185,072 $`\color{green}{\text{(−0.03\%)}}`$ |
| &nbsp;&nbsp;└&nbsp;[AllFieldsProofs](https://github.com/dan-blank/gln-compact/tree/main/ArtinConjecture/AllFieldsProofs) | 449,907 | 449,518 $`\color{green}{\text{(−0.1\%)}}`$ | 26,062 | 26,001 $`\color{green}{\text{(−0.2\%)}}`$ |
| &nbsp;&nbsp;└&nbsp;the&nbsp;rest | 2,079,052 | same | 159,071 | same |
| [ForMathlib](https://github.com/dan-blank/gln-compact/tree/main/ForMathlib) | 88,863 | same | 9,424 | same |
| &nbsp;&nbsp;└&nbsp;[Compatibility](https://github.com/dan-blank/gln-compact/tree/main/ForMathlib/Compatibility) | 3,461 | same | 1,409 | same |
| &nbsp;&nbsp;└&nbsp;the&nbsp;rest | 85,402 | same | 8,015 | same |
| [GaussianModel](https://github.com/dan-blank/gln-compact/tree/main/GaussianModel) | 2,914,985 | 2,914,942 $`\color{green}{\text{(−0.001\%)}}`$ | 305,730 | same |
| [ZilberPink](https://github.com/dan-blank/gln-compact/tree/main/ZilberPink) | 158,620 | 137,608 $`\color{green}{\text{(−13.2\%)}}`$ | 8,877 | 7,828 $`\color{green}{\text{(−11.8\%)}}`$ |
| all others, unchanged | 5,004,197 | same | 363,175 | same |

<details>
<summary>The others, unchanged: 7 folders and Challenge.lean</summary>

| Folder | Code lines | Theorems |
|:--|--:|--:|
| [AutomorphicForms](https://github.com/dan-blank/gln-compact/tree/main/AutomorphicForms) | 598,537 | 46,149 |
| [Functoriality](https://github.com/dan-blank/gln-compact/tree/main/Functoriality) | 2,455,518 | 173,567 |
| [Motives](https://github.com/dan-blank/gln-compact/tree/main/Motives) | 154,375 | 12,631 |
| [PCurvature](https://github.com/dan-blank/gln-compact/tree/main/PCurvature) | 60,797 | 5,987 |
| [PadicHodgeTheory](https://github.com/dan-blank/gln-compact/tree/main/PadicHodgeTheory) | 31,398 | 2,499 |
| [Reciprocity](https://github.com/dan-blank/gln-compact/tree/main/Reciprocity) | 1,509,894 | 109,144 |
| [Results](https://github.com/dan-blank/gln-compact/tree/main/Results) | 167,509 | 12,750 |
| Challenge.lean | 26,169 | 448 |

</details>

Code lines: without blank lines (1,718,770, in the original 1,832,537) and comment lines (7, in the original 1). Theorems: `theorem` and `lemma`, private ones too.

✓: after the changes all files of the folder compile with Lean 4.34.1. Without it: no compile of the whole folder is on record.

<details>
<summary>History, folder by folder</summary>

Steps: clear fixes (deprecated names, unused `simp` arguments, tactics without effect, imports not needed, and the like); unused (declarations that nothing uses are deleted); duplicates (equal statements are kept once); `simp only` (`simp` calls name the lemmas they use).

**[AbcConjecture/NumberFields](https://github.com/dan-blank/gln-compact/commits/main/AbcConjecture/NumberFields)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-30 | unused, 3,786 declarations (AbcConjecture/NumberFields/ThetaHeights) | 378,702 → 324,289 $`\color{green}{\text{(−14.4\%)}}`$ | 20,000 → 17,463 $`\color{green}{\text{(−12.7\%)}}`$ |
| 2026-12-30 | unused, 785 declarations | 324,289 → 312,244 $`\color{green}{\text{(−3.7\%)}}`$ | 17,463 → 16,987 $`\color{green}{\text{(−2.7\%)}}`$ |
| 2026-12-30 | unused, 5,796 declarations | 312,244 → 246,402 $`\color{green}{\text{(−21.1\%)}}`$ | 16,987 → 13,431 $`\color{green}{\text{(−20.9\%)}}`$ |

**[AbcConjecture/NumberFields/ThetaHeights](https://github.com/dan-blank/gln-compact/commits/main/AbcConjecture/NumberFields/ThetaHeights)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-30 | unused, 3,786 declarations | 88,421 → 34,008 $`\color{green}{\text{(−61.5\%)}}`$ | 4,196 → 1,659 $`\color{green}{\text{(−60.5\%)}}`$ |
| 2026-12-30 | unused, 785 declarations (AbcConjecture/NumberFields) | 34,008 → 34,076 $`\color{orange}{\text{(+0.2\%)}}`$ | 1,659 |
| 2026-12-30 | unused, 5,796 declarations (AbcConjecture/NumberFields) | 34,076 → 33,899 $`\color{green}{\text{(−0.5\%)}}`$ | 1,659 → 1,655 $`\color{green}{\text{(−0.2\%)}}`$ |

**[AbelianVarieties/IsogenyEstimate](https://github.com/dan-blank/gln-compact/commits/main/AbelianVarieties/IsogenyEstimate)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-30 | clear fixes, 865 edits | 43,350 → 42,937 $`\color{green}{\text{(−1.0\%)}}`$ | 2,469 |
| 2026-12-30 | assume: AbelianVarieties/IsogenyEstimate, 41 assumptions | 42,937 → 42,935 $`\color{green}{\text{(−0.005\%)}}`$ | 2,469 |
| 2026-12-30 | unused, 2,103 declarations | 42,935 → 13,289 $`\color{green}{\text{(−69.0\%)}}`$ | 2,469 → 752 $`\color{green}{\text{(−69.5\%)}}`$ |
| 2026-12-30 | unused, 368 declarations | 13,289 → 9,042 $`\color{green}{\text{(−32.0\%)}}`$ | 752 → 501 $`\color{green}{\text{(−33.4\%)}}`$ |

**[AbelianVarieties/MumfordTate/ThetaModels](https://github.com/dan-blank/gln-compact/commits/main/AbelianVarieties/MumfordTate/ThetaModels)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-30 | unused, 461 declarations | 26,038 → 19,719 $`\color{green}{\text{(−24.3\%)}}`$ | 1,232 → 874 $`\color{green}{\text{(−29.1\%)}}`$ |

**[AlgebraicGeometry/CurvesAndAbelianSchemes](https://github.com/dan-blank/gln-compact/commits/main/AlgebraicGeometry/CurvesAndAbelianSchemes)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-30 | clear fixes, 25,627 edits | 736,644 → 729,041 $`\color{green}{\text{(−1.0\%)}}`$ | 41,493 |
| 2026-12-30 | unused, 4,948 declarations | 729,041 → 684,426 $`\color{green}{\text{(−6.1\%)}}`$ | 41,493 → 36,994 $`\color{green}{\text{(−10.8\%)}}`$ |
| 2026-12-30 | duplicates, 1,350 statements | 684,426 → 672,354 $`\color{green}{\text{(−1.8\%)}}`$ | 36,994 → 35,969 $`\color{green}{\text{(−2.8\%)}}`$ |

**[AnabelianGeometry](https://github.com/dan-blank/gln-compact/commits/main/AnabelianGeometry)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-30 | clear fixes, 35 edits (AnabelianGeometry/HilbertianFields) | 3,822,743 → 3,822,739 $`\color{green}{\text{(−0.0001\%)}}`$ | 207,082 |
| 2026-12-30 | `simp only`, 176 calls (AnabelianGeometry/HilbertianFields) | 3,822,739 → 3,822,822 $`\color{orange}{\text{(+0.002\%)}}`$ | 207,082 |
| 2026-12-30 | unused, 1,211 declarations | 3,822,822 → 3,814,993 $`\color{green}{\text{(−0.2\%)}}`$ | 207,082 → 206,319 $`\color{green}{\text{(−0.4\%)}}`$ |
| 2026-12-31 | unused, 31,280 declarations (AnabelianGeometry/Foundations) | 3,814,993 → 3,385,594 $`\color{green}{\text{(−11.3\%)}}`$ | 206,319 → 187,997 $`\color{green}{\text{(−8.9\%)}}`$ |
| 2026-12-31 | unused, 14,443 declarations (AnabelianGeometry/Foundations) | 3,385,594 → 3,164,444 $`\color{green}{\text{(−6.5\%)}}`$ | 187,997 → 178,125 $`\color{green}{\text{(−5.3\%)}}`$ |

**[AnabelianGeometry/Foundations](https://github.com/dan-blank/gln-compact/commits/main/AnabelianGeometry/Foundations)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-30 | unused, 1,211 declarations (AnabelianGeometry) | 1,196,703 → 1,196,693 $`\color{green}{\text{(−0.001\%)}}`$ | 55,659 → 55,656 $`\color{green}{\text{(−0.01\%)}}`$ |
| 2026-12-31 | unused, 31,280 declarations | 1,196,693 → 767,614 $`\color{green}{\text{(−35.9\%)}}`$ | 55,656 → 37,350 $`\color{green}{\text{(−32.9\%)}}`$ |
| 2026-12-31 | unused, 14,443 declarations | 767,614 → 546,464 $`\color{green}{\text{(−28.8\%)}}`$ | 37,350 → 27,478 $`\color{green}{\text{(−26.4\%)}}`$ |

**[AnabelianGeometry/HilbertianFields](https://github.com/dan-blank/gln-compact/commits/main/AnabelianGeometry/HilbertianFields)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-30 | clear fixes, 35 edits | 6,364 → 6,360 $`\color{green}{\text{(−0.1\%)}}`$ | 430 |
| 2026-12-30 | `simp only`, 176 calls | 6,360 → 6,443 $`\color{orange}{\text{(+1.3\%)}}`$ | 430 |
| 2026-12-30 | unused, 1,211 declarations (AnabelianGeometry) | 6,443 → 2,735 $`\color{green}{\text{(−57.6\%)}}`$ | 430 → 164 $`\color{green}{\text{(−61.9\%)}}`$ |

**[ArtinConjecture/AllFieldsProofs](https://github.com/dan-blank/gln-compact/commits/main/ArtinConjecture/AllFieldsProofs)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-31 | duplicates, 37 statements | 449,907 → 449,518 $`\color{green}{\text{(−0.1\%)}}`$ | 26,062 → 26,001 $`\color{green}{\text{(−0.2\%)}}`$ |

**[ForMathlib/Compatibility](https://github.com/dan-blank/gln-compact/commits/main/ForMathlib/Compatibility)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-30 | clear fixes, 295 edits | 3,461 | 1,409 |

**[GaussianModel](https://github.com/dan-blank/gln-compact/commits/main/GaussianModel)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-30 | clear fixes, 43 edits | 2,914,985 → 2,914,942 $`\color{green}{\text{(−0.001\%)}}`$ | 305,730 |

**[ZilberPink](https://github.com/dan-blank/gln-compact/commits/main/ZilberPink)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-30 | unused, 2,103 declarations (AbelianVarieties/IsogenyEstimate) | 158,620 → 157,828 $`\color{green}{\text{(−0.5\%)}}`$ | 8,877 → 8,844 $`\color{green}{\text{(−0.4\%)}}`$ |
| 2026-12-30 | unused, 3,786 declarations (AbcConjecture/NumberFields/ThetaHeights) | 157,828 → 157,856 $`\color{orange}{\text{(+0.02\%)}}`$ | 8,844 |
| 2026-12-30 | unused, 2,317 declarations | 157,856 → 137,609 $`\color{green}{\text{(−12.8\%)}}`$ | 8,844 → 7,828 $`\color{green}{\text{(−11.5\%)}}`$ |
| 2026-12-30 | unused, 368 declarations (AbelianVarieties/IsogenyEstimate) | 137,609 → 137,608 $`\color{green}{\text{(−0.001\%)}}`$ | 7,828 |

The `simp only` steps make the text longer on purpose, by 83 lines so far: a call that names its lemmas is more stable when a library changes, and shows what the step rests on.

</details>

<!-- progress: end -->

The original readme is below:

----

12/25/66–12/25/26,\
anonymous,\
Langlands reciprocity, Ramanujan, Selberg, etc. for $\mathrm{GL}_n$ over number fields, algebraicity of $\lambda = 1/4$ Maass forms, grand Riemann, Riemann and automorphy for motives, Fontaine–Mazur for abelian varieties, etc. may be found in [`Challenge.lean`](Challenge.lean). Eclectic fun, too: cusp forms as covers, and play with anabelian reciprocity.
