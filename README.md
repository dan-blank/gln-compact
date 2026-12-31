This is a modified version of [constantterm/gln](https://github.com/constantterm/gln), starting from commit `9924a353b` (29 December 2026, tag `original`).

The aim is to make the proof smaller and easier to read without changing its main theorems in `Challenge.lean`: unused and repeated declarations are removed, and results that [Mathlib](https://mathlib.org/), [TauCeti](https://taucetiproject.org/) or other libraries already have are cited from there.

Since building the thing is quite compute heavy (see https://math.mit.edu/%7Edrew/gln/ for more details), I currently don't plan to merge potential contributions, sorry! I treat this repo mostly as test bed for a static analysis tool I am currently working on (not yet published, but planning to).

Like the original, it is licensed under the Apache License 2.0; see [`LICENSE`](LICENSE).

Parts of this repository correspond to earlier published work, among it Anthropic's [Fermat's Last Theorem in Lean 4](https://github.com/anthropics/fermats-last-theorem) and, through it, the FLT project and Mathlib; see [`NOTICE`](NOTICE) and [`ATTRIBUTION.md`](ATTRIBUTION.md).

The changes in this repo are produced using static analysis and LLMs.

<!-- progress: start (this part is written by a script) -->

## Progress

So far 2,213,763 code lines fewer $`\color{green}{\text{(−13.5\%)}}`$ than in the original, and 139,726 theorems fewer $`\color{green}{\text{(−11.6\%)}}`$. Worked on: 15 of 15 folders.

| Folder | Code lines<br>before | <br>now (%) | Theorems<br>before | <br>now (%) |
|:--|--:|--:|--:|--:|
| **All** | 16,369,609 | 14,155,846 $`\color{green}{\text{(−13.5\%)}}`$ | 1,199,619 | 1,059,893 $`\color{green}{\text{(−11.6\%)}}`$ |
| [AbcConjecture](https://github.com/dan-blank/gln-compact/tree/main/AbcConjecture) | 615,215 | 452,103 $`\color{green}{\text{(−26.5\%)}}`$ | 45,644 | 36,944 $`\color{green}{\text{(−19.1\%)}}`$ |
| [AbelianVarieties](https://github.com/dan-blank/gln-compact/tree/main/AbelianVarieties) | 355,115 | 253,671 $`\color{green}{\text{(−28.6\%)}}`$ | 25,262 | 18,386 $`\color{green}{\text{(−27.2\%)}}`$ |
| [AlgebraicGeometry](https://github.com/dan-blank/gln-compact/tree/main/AlgebraicGeometry) | 880,912 | 749,524 $`\color{green}{\text{(−14.9\%)}}`$ | 49,292 | 38,627 $`\color{green}{\text{(−21.6\%)}}`$ |
| [AnabelianGeometry](https://github.com/dan-blank/gln-compact/tree/main/AnabelianGeometry) | 3,822,743 | 2,655,839 $`\color{green}{\text{(−30.5\%)}}`$ | 207,082 | 149,202 $`\color{green}{\text{(−28.0\%)}}`$ |
| [ArtinConjecture](https://github.com/dan-blank/gln-compact/tree/main/ArtinConjecture) | 2,528,959 | 2,367,184 $`\color{green}{\text{(−6.4\%)}}`$ | 185,133 | 173,065 $`\color{green}{\text{(−6.5\%)}}`$ |
| [AutomorphicForms](https://github.com/dan-blank/gln-compact/tree/main/AutomorphicForms) | 598,537 | 591,620 $`\color{green}{\text{(−1.2\%)}}`$ | 46,149 | 45,407 $`\color{green}{\text{(−1.6\%)}}`$ |
| [ForMathlib](https://github.com/dan-blank/gln-compact/tree/main/ForMathlib) | 88,863 | 52,990 $`\color{green}{\text{(−40.4\%)}}`$ | 9,424 | 5,190 $`\color{green}{\text{(−44.9\%)}}`$ |
| [Functoriality](https://github.com/dan-blank/gln-compact/tree/main/Functoriality) | 2,455,518 | 2,232,374 $`\color{green}{\text{(−9.1\%)}}`$ | 173,567 | 157,270 $`\color{green}{\text{(−9.4\%)}}`$ |
| [GaussianModel](https://github.com/dan-blank/gln-compact/tree/main/GaussianModel) | 2,914,985 | 2,814,507 $`\color{green}{\text{(−3.4\%)}}`$ | 305,730 | 292,862 $`\color{green}{\text{(−4.2\%)}}`$ |
| [Motives](https://github.com/dan-blank/gln-compact/tree/main/Motives) | 154,375 | 149,290 $`\color{green}{\text{(−3.3\%)}}`$ | 12,631 | 11,921 $`\color{green}{\text{(−5.6\%)}}`$ |
| [PCurvature](https://github.com/dan-blank/gln-compact/tree/main/PCurvature) | 60,797 | 59,927 $`\color{green}{\text{(−1.4\%)}}`$ | 5,987 | 5,833 $`\color{green}{\text{(−2.6\%)}}`$ |
| [PadicHodgeTheory](https://github.com/dan-blank/gln-compact/tree/main/PadicHodgeTheory) | 31,398 | 30,063 $`\color{green}{\text{(−4.3\%)}}`$ | 2,499 | 2,397 $`\color{green}{\text{(−4.1\%)}}`$ |
| [Reciprocity](https://github.com/dan-blank/gln-compact/tree/main/Reciprocity) | 1,509,894 | 1,468,576 $`\color{green}{\text{(−2.7\%)}}`$ | 109,144 | 104,525 $`\color{green}{\text{(−4.2\%)}}`$ |
| [Results](https://github.com/dan-blank/gln-compact/tree/main/Results) | 167,509 | 165,446 $`\color{green}{\text{(−1.2\%)}}`$ | 12,750 | 12,597 $`\color{green}{\text{(−1.2\%)}}`$ |
| [ZilberPink](https://github.com/dan-blank/gln-compact/tree/main/ZilberPink) | 158,620 | 86,563 $`\color{green}{\text{(−45.4\%)}}`$ | 8,877 | 5,219 $`\color{green}{\text{(−41.2\%)}}`$ |
| Challenge.lean | 26,169 | same | 448 | same |

<details>
<summary>With sub-folders</summary>

| Folder | Code lines<br>before | <br>now (%) | Theorems<br>before | <br>now (%) |
|:--|--:|--:|--:|--:|
| [AbcConjecture](https://github.com/dan-blank/gln-compact/tree/main/AbcConjecture) | 615,215 | 452,103 $`\color{green}{\text{(−26.5\%)}}`$ | 45,644 | 36,944 $`\color{green}{\text{(−19.1\%)}}`$ |
| &nbsp;&nbsp;└&nbsp;[NumberFields](https://github.com/dan-blank/gln-compact/tree/main/AbcConjecture/NumberFields) | 378,702 | 227,497 $`\color{green}{\text{(−39.9\%)}}`$ | 20,000 | 12,283 $`\color{green}{\text{(−38.6\%)}}`$ |
| &nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;└&nbsp;[ThetaHeights](https://github.com/dan-blank/gln-compact/tree/main/AbcConjecture/NumberFields/ThetaHeights) | 88,421 | 33,201 $`\color{green}{\text{(−62.5\%)}}`$ | 4,196 | 1,607 $`\color{green}{\text{(−61.7\%)}}`$ |
| &nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;└&nbsp;the&nbsp;rest | 290,281 | 194,296 $`\color{green}{\text{(−33.1\%)}}`$ | 15,804 | 10,676 $`\color{green}{\text{(−32.4\%)}}`$ |
| &nbsp;&nbsp;└&nbsp;the&nbsp;rest | 236,513 | 224,606 $`\color{green}{\text{(−5.0\%)}}`$ | 25,644 | 24,661 $`\color{green}{\text{(−3.8\%)}}`$ |
| [AbelianVarieties](https://github.com/dan-blank/gln-compact/tree/main/AbelianVarieties) | 355,115 | 253,671 $`\color{green}{\text{(−28.6\%)}}`$ | 25,262 | 18,386 $`\color{green}{\text{(−27.2\%)}}`$ |
| &nbsp;&nbsp;└&nbsp;[IsogenyEstimate](https://github.com/dan-blank/gln-compact/tree/main/AbelianVarieties/IsogenyEstimate) | 43,350 | 430 $`\color{green}{\text{(−99.0\%)}}`$ | 2,469 | 6 $`\color{green}{\text{(−99.8\%)}}`$ |
| &nbsp;&nbsp;└&nbsp;[MumfordTate](https://github.com/dan-blank/gln-compact/tree/main/AbelianVarieties/MumfordTate) | 114,608 | 98,856 $`\color{green}{\text{(−13.7\%)}}`$ | 5,905 | 4,970 $`\color{green}{\text{(−15.8\%)}}`$ |
| &nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;└&nbsp;[ThetaModels](https://github.com/dan-blank/gln-compact/tree/main/AbelianVarieties/MumfordTate/ThetaModels) | 26,038 | 18,244 $`\color{green}{\text{(−29.9\%)}}`$ | 1,232 | 821 $`\color{green}{\text{(−33.4\%)}}`$ |
| &nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;└&nbsp;the&nbsp;rest | 88,570 | 80,612 $`\color{green}{\text{(−9.0\%)}}`$ | 4,673 | 4,149 $`\color{green}{\text{(−11.2\%)}}`$ |
| &nbsp;&nbsp;└&nbsp;the&nbsp;rest | 197,157 | 154,385 $`\color{green}{\text{(−21.7\%)}}`$ | 16,888 | 13,410 $`\color{green}{\text{(−20.6\%)}}`$ |
| [AlgebraicGeometry](https://github.com/dan-blank/gln-compact/tree/main/AlgebraicGeometry) | 880,912 | 749,524 $`\color{green}{\text{(−14.9\%)}}`$ | 49,292 | 38,627 $`\color{green}{\text{(−21.6\%)}}`$ |
| &nbsp;&nbsp;└&nbsp;[CurvesAndAbelianSchemes](https://github.com/dan-blank/gln-compact/tree/main/AlgebraicGeometry/CurvesAndAbelianSchemes) | 736,644 | 615,031 $`\color{green}{\text{(−16.5\%)}}`$ | 41,493 | 31,668 $`\color{green}{\text{(−23.7\%)}}`$ |
| &nbsp;&nbsp;└&nbsp;the&nbsp;rest | 144,268 | 134,493 $`\color{green}{\text{(−6.8\%)}}`$ | 7,799 | 6,959 $`\color{green}{\text{(−10.8\%)}}`$ |
| [AnabelianGeometry](https://github.com/dan-blank/gln-compact/tree/main/AnabelianGeometry) | 3,822,743 | 2,655,839 $`\color{green}{\text{(−30.5\%)}}`$ | 207,082 | 149,202 $`\color{green}{\text{(−28.0\%)}}`$ |
| &nbsp;&nbsp;└&nbsp;[Foundations](https://github.com/dan-blank/gln-compact/tree/main/AnabelianGeometry/Foundations) | 1,196,703 | 542,262 $`\color{green}{\text{(−54.7\%)}}`$ | 55,659 | 27,372 $`\color{green}{\text{(−50.8\%)}}`$ |
| &nbsp;&nbsp;└&nbsp;[HilbertianFields](https://github.com/dan-blank/gln-compact/tree/main/AnabelianGeometry/HilbertianFields) | 6,364 | 2,613 $`\color{green}{\text{(−58.9\%)}}`$ | 430 | 164 $`\color{green}{\text{(−61.9\%)}}`$ |
| &nbsp;&nbsp;└&nbsp;the&nbsp;rest | 2,619,676 | 2,110,964 $`\color{green}{\text{(−19.4\%)}}`$ | 150,993 | 121,666 $`\color{green}{\text{(−19.4\%)}}`$ |
| [ArtinConjecture](https://github.com/dan-blank/gln-compact/tree/main/ArtinConjecture) | 2,528,959 | 2,367,184 $`\color{green}{\text{(−6.4\%)}}`$ | 185,133 | 173,065 $`\color{green}{\text{(−6.5\%)}}`$ |
| &nbsp;&nbsp;└&nbsp;[AllFieldsProofs](https://github.com/dan-blank/gln-compact/tree/main/ArtinConjecture/AllFieldsProofs) | 449,907 | 429,444 $`\color{green}{\text{(−4.5\%)}}`$ | 26,062 | 24,658 $`\color{green}{\text{(−5.4\%)}}`$ |
| &nbsp;&nbsp;└&nbsp;[SolubleLayers](https://github.com/dan-blank/gln-compact/tree/main/ArtinConjecture/SolubleLayers) | 496,581 | 428,437 $`\color{green}{\text{(−13.7\%)}}`$ | 44,994 | 39,270 $`\color{green}{\text{(−12.7\%)}}`$ |
| &nbsp;&nbsp;└&nbsp;the&nbsp;rest | 1,582,471 | 1,509,303 $`\color{green}{\text{(−4.6\%)}}`$ | 114,077 | 109,137 $`\color{green}{\text{(−4.3\%)}}`$ |
| [ForMathlib](https://github.com/dan-blank/gln-compact/tree/main/ForMathlib) | 88,863 | 52,990 $`\color{green}{\text{(−40.4\%)}}`$ | 9,424 | 5,190 $`\color{green}{\text{(−44.9\%)}}`$ |
| &nbsp;&nbsp;└&nbsp;[Compatibility](https://github.com/dan-blank/gln-compact/tree/main/ForMathlib/Compatibility) | 3,461 | 1,039 $`\color{green}{\text{(−70.0\%)}}`$ | 1,409 | 257 $`\color{green}{\text{(−81.8\%)}}`$ |
| &nbsp;&nbsp;└&nbsp;the&nbsp;rest | 85,402 | 51,951 $`\color{green}{\text{(−39.2\%)}}`$ | 8,015 | 4,933 $`\color{green}{\text{(−38.5\%)}}`$ |

</details>

Code lines: without blank lines (1,621,588, in the original 1,832,537) and comment lines (7, in the original 1). Theorems: `theorem` and `lemma`, private ones too.

<details>
<summary>History, folder by folder</summary>

Steps: clear fixes (deprecated names, unused `simp` arguments, tactics without effect, imports not needed, and the like); unused (declarations that nothing uses are deleted); duplicates (equal statements are kept once); `simp only` (`simp` calls name the lemmas they use).

**Several folders**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-30 | clear fixes, 35 edits (AnabelianGeometry/HilbertianFields) | 16,369,609 → 16,369,605 $`\color{green}{\text{(−0.00002\%)}}`$ | 1,199,619 |
| 2026-12-30 | clear fixes, 865 edits (AbelianVarieties/IsogenyEstimate) | 16,369,605 → 16,369,192 $`\color{green}{\text{(−0.003\%)}}`$ | 1,199,619 |
| 2026-12-30 | `simp only`, 176 calls (AnabelianGeometry/HilbertianFields) | 16,369,192 → 16,369,275 $`\color{orange}{\text{(+0.001\%)}}`$ | 1,199,619 |
| 2026-12-30 | clear fixes, 25,627 edits (AlgebraicGeometry/CurvesAndAbelianSchemes) | 16,369,275 → 16,361,672 $`\color{green}{\text{(−0.05\%)}}`$ | 1,199,619 |
| 2026-12-30 | clear fixes, 43 edits (GaussianModel) | 16,361,672 → 16,361,629 $`\color{green}{\text{(−0.0003\%)}}`$ | 1,199,619 |
| 2026-12-30 | clear fixes, 295 edits (ForMathlib/Compatibility) | 16,361,629 | 1,199,619 |
| 2026-12-30 | unused, 4,948 declarations (AlgebraicGeometry/CurvesAndAbelianSchemes) | 16,361,629 → 16,317,014 $`\color{green}{\text{(−0.3\%)}}`$ | 1,199,619 → 1,195,120 $`\color{green}{\text{(−0.4\%)}}`$ |
| 2026-12-30 | assume: AbelianVarieties/IsogenyEstimate, 41 assumptions (AbelianVarieties/IsogenyEstimate) | 16,317,014 → 16,317,012 $`\color{green}{\text{(−0.00001\%)}}`$ | 1,195,120 |
| 2026-12-30 | unused, 2,103 declarations (AbelianVarieties/IsogenyEstimate) | 16,317,012 → 16,286,574 $`\color{green}{\text{(−0.2\%)}}`$ | 1,195,120 → 1,193,370 $`\color{green}{\text{(−0.1\%)}}`$ |
| 2026-12-30 | unused, 461 declarations (AbelianVarieties/MumfordTate/ThetaModels) | 16,286,574 → 16,280,255 $`\color{green}{\text{(−0.04\%)}}`$ | 1,193,370 → 1,193,012 $`\color{green}{\text{(−0.03\%)}}`$ |
| 2026-12-30 | duplicates, 1,350 statements (AlgebraicGeometry/CurvesAndAbelianSchemes) | 16,280,255 → 16,268,183 $`\color{green}{\text{(−0.1\%)}}`$ | 1,193,012 → 1,191,987 $`\color{green}{\text{(−0.1\%)}}`$ |
| 2026-12-30 | unused, 3,786 declarations (AbcConjecture/NumberFields/ThetaHeights) | 16,268,183 → 16,213,798 $`\color{green}{\text{(−0.3\%)}}`$ | 1,191,987 → 1,189,450 $`\color{green}{\text{(−0.2\%)}}`$ |
| 2026-12-30 | unused, 2,317 declarations (ZilberPink) | 16,213,798 → 16,193,551 $`\color{green}{\text{(−0.1\%)}}`$ | 1,189,450 → 1,188,434 $`\color{green}{\text{(−0.1\%)}}`$ |
| 2026-12-30 | unused, 785 declarations (AbcConjecture/NumberFields) | 16,193,551 → 16,181,506 $`\color{green}{\text{(−0.1\%)}}`$ | 1,188,434 → 1,187,958 $`\color{green}{\text{(−0.04\%)}}`$ |
| 2026-12-30 | unused, 368 declarations (AbelianVarieties/IsogenyEstimate) | 16,181,506 → 16,177,258 $`\color{green}{\text{(−0.03\%)}}`$ | 1,187,958 → 1,187,707 $`\color{green}{\text{(−0.02\%)}}`$ |
| 2026-12-30 | unused, 1,211 declarations (AnabelianGeometry) | 16,177,258 → 16,164,583 $`\color{green}{\text{(−0.1\%)}}`$ | 1,187,707 → 1,186,664 $`\color{green}{\text{(−0.1\%)}}`$ |
| 2026-12-30 | unused, 5,796 declarations (AbcConjecture/NumberFields) | 16,164,583 → 16,098,679 $`\color{green}{\text{(−0.4\%)}}`$ | 1,186,664 → 1,183,108 $`\color{green}{\text{(−0.3\%)}}`$ |
| 2026-12-31 | duplicates, 37 statements (ArtinConjecture/AllFieldsProofs) | 16,098,679 → 16,098,290 $`\color{green}{\text{(−0.002\%)}}`$ | 1,183,108 → 1,183,047 $`\color{green}{\text{(−0.01\%)}}`$ |
| 2026-12-31 | unused, 31,280 declarations (AnabelianGeometry/Foundations) | 16,098,290 → 15,668,891 $`\color{green}{\text{(−2.7\%)}}`$ | 1,183,047 → 1,164,725 $`\color{green}{\text{(−1.5\%)}}`$ |
| 2026-12-31 | unused, 14,443 declarations (AnabelianGeometry/Foundations) | 15,668,891 → 15,447,741 $`\color{green}{\text{(−1.4\%)}}`$ | 1,164,725 → 1,154,853 $`\color{green}{\text{(−0.8\%)}}`$ |
| 2026-12-31 | drop: 21 folders, 41682 declarations | 15,447,741 → 14,910,918 $`\color{green}{\text{(−3.5\%)}}`$ | 1,154,853 → 1,123,372 $`\color{green}{\text{(−2.7\%)}}`$ |
| 2026-12-31 | duplicates, 2,959 statements (ArtinConjecture/SolubleLayers) | 14,910,918 → 14,883,485 $`\color{green}{\text{(−0.2\%)}}`$ | 1,123,372 → 1,121,092 $`\color{green}{\text{(−0.2\%)}}`$ |
| 2026-12-31 | dedup: all folders, 3838 statements (AlgebraicGeometry/CurvesAndAbelianSchemes) | 14,883,485 → 14,838,764 $`\color{green}{\text{(−0.3\%)}}`$ | 1,121,092 → 1,118,265 $`\color{green}{\text{(−0.3\%)}}`$ |
| 2026-12-31 | dedup: copied sets, 42 statements | 14,838,764 → 14,835,814 $`\color{green}{\text{(−0.02\%)}}`$ | 1,118,265 → 1,117,984 $`\color{green}{\text{(−0.03\%)}}`$ |
| 2026-12-31 | unused, 2,887 declarations (AbcConjecture) | 14,835,814 → 14,805,741 $`\color{green}{\text{(−0.2\%)}}`$ | 1,117,984 → 1,115,937 $`\color{green}{\text{(−0.2\%)}}`$ |
| 2026-12-31 | unused, 2,507 declarations (AbelianVarieties) | 14,805,741 → 14,778,936 $`\color{green}{\text{(−0.2\%)}}`$ | 1,115,937 → 1,114,127 $`\color{green}{\text{(−0.2\%)}}`$ |
| 2026-12-31 | unused, 2,612 declarations (AlgebraicGeometry) | 14,778,936 → 14,756,776 $`\color{green}{\text{(−0.1\%)}}`$ | 1,114,127 → 1,111,821 $`\color{green}{\text{(−0.2\%)}}`$ |
| 2026-12-31 | unused, 2,810 declarations (AnabelianGeometry) | 14,756,776 → 14,735,423 $`\color{green}{\text{(−0.1\%)}}`$ | 1,111,821 → 1,110,470 $`\color{green}{\text{(−0.1\%)}}`$ |
| 2026-12-31 | unused, 14,992 declarations (ArtinConjecture) | 14,735,423 → 14,601,739 $`\color{green}{\text{(−0.9\%)}}`$ | 1,110,470 → 1,100,761 $`\color{green}{\text{(−0.9\%)}}`$ |
| 2026-12-31 | unused, 932 declarations (AutomorphicForms) | 14,601,739 → 14,595,189 $`\color{green}{\text{(−0.04\%)}}`$ | 1,100,761 → 1,100,057 $`\color{green}{\text{(−0.1\%)}}`$ |
| 2026-12-31 | unused, 3,606 declarations (ForMathlib) | 14,595,189 → 14,568,247 $`\color{green}{\text{(−0.2\%)}}`$ | 1,100,057 → 1,096,803 $`\color{green}{\text{(−0.3\%)}}`$ |
| 2026-12-31 | unused, 20,356 declarations (Functoriality) | 14,568,247 → 14,345,217 $`\color{green}{\text{(−1.5\%)}}`$ | 1,096,803 → 1,080,515 $`\color{green}{\text{(−1.5\%)}}`$ |
| 2026-12-31 | unused, 13,645 declarations (GaussianModel) | 14,345,217 → 14,246,764 $`\color{green}{\text{(−0.7\%)}}`$ | 1,080,515 → 1,067,807 $`\color{green}{\text{(−1.2\%)}}`$ |
| 2026-12-31 | unused, 770 declarations (Motives) | 14,246,764 → 14,242,140 $`\color{green}{\text{(−0.03\%)}}`$ | 1,067,807 → 1,067,119 $`\color{green}{\text{(−0.1\%)}}`$ |
| 2026-12-31 | unused, 156 declarations (PCurvature) | 14,242,140 → 14,241,270 $`\color{green}{\text{(−0.01\%)}}`$ | 1,067,119 → 1,066,965 $`\color{green}{\text{(−0.01\%)}}`$ |
| 2026-12-31 | unused, 72 declarations (PadicHodgeTheory) | 14,241,270 → 14,240,475 $`\color{green}{\text{(−0.01\%)}}`$ | 1,066,965 → 1,066,901 $`\color{green}{\text{(−0.01\%)}}`$ |
| 2026-12-31 | unused, 5,428 declarations (Reciprocity) | 14,240,475 → 14,199,157 $`\color{green}{\text{(−0.3\%)}}`$ | 1,066,901 → 1,062,282 $`\color{green}{\text{(−0.4\%)}}`$ |
| 2026-12-31 | unused, 441 declarations (Results) | 14,199,157 → 14,197,143 $`\color{green}{\text{(−0.01\%)}}`$ | 1,062,282 → 1,062,131 $`\color{green}{\text{(−0.01\%)}}`$ |
| 2026-12-31 | unused, 3,231 declarations (ZilberPink) | 14,197,143 → 14,155,846 $`\color{green}{\text{(−0.3\%)}}`$ | 1,062,131 → 1,059,893 $`\color{green}{\text{(−0.2\%)}}`$ |

**[AbcConjecture](https://github.com/dan-blank/gln-compact/commits/main/AbcConjecture)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-30 | unused, 3,786 declarations (AbcConjecture/NumberFields/ThetaHeights) | 615,215 → 560,802 $`\color{green}{\text{(−8.8\%)}}`$ | 45,644 → 43,107 $`\color{green}{\text{(−5.6\%)}}`$ |
| 2026-12-30 | unused, 785 declarations (AbcConjecture/NumberFields) | 560,802 → 548,757 $`\color{green}{\text{(−2.1\%)}}`$ | 43,107 → 42,631 $`\color{green}{\text{(−1.1\%)}}`$ |
| 2026-12-30 | unused, 5,796 declarations (AbcConjecture/NumberFields) | 548,757 → 482,915 $`\color{green}{\text{(−12.0\%)}}`$ | 42,631 → 39,075 $`\color{green}{\text{(−8.3\%)}}`$ |
| 2026-12-31 | dedup: copied sets, 42 statements | 482,915 → 482,176 $`\color{green}{\text{(−0.2\%)}}`$ | 39,075 → 38,991 $`\color{green}{\text{(−0.2\%)}}`$ |
| 2026-12-31 | unused, 2,887 declarations | 482,176 → 452,103 $`\color{green}{\text{(−6.2\%)}}`$ | 38,991 → 36,944 $`\color{green}{\text{(−5.2\%)}}`$ |

**[AbcConjecture/NumberFields](https://github.com/dan-blank/gln-compact/commits/main/AbcConjecture/NumberFields)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-30 | unused, 3,786 declarations (AbcConjecture/NumberFields/ThetaHeights) | 378,702 → 324,289 $`\color{green}{\text{(−14.4\%)}}`$ | 20,000 → 17,463 $`\color{green}{\text{(−12.7\%)}}`$ |
| 2026-12-30 | unused, 785 declarations | 324,289 → 312,244 $`\color{green}{\text{(−3.7\%)}}`$ | 17,463 → 16,987 $`\color{green}{\text{(−2.7\%)}}`$ |
| 2026-12-30 | unused, 5,796 declarations | 312,244 → 246,402 $`\color{green}{\text{(−21.1\%)}}`$ | 16,987 → 13,431 $`\color{green}{\text{(−20.9\%)}}`$ |
| 2026-12-31 | dedup: copied sets, 42 statements | 246,402 → 245,663 $`\color{green}{\text{(−0.3\%)}}`$ | 13,431 → 13,347 $`\color{green}{\text{(−0.6\%)}}`$ |
| 2026-12-31 | unused, 2,887 declarations (AbcConjecture) | 245,663 → 227,497 $`\color{green}{\text{(−7.4\%)}}`$ | 13,347 → 12,283 $`\color{green}{\text{(−8.0\%)}}`$ |

**[AbcConjecture/NumberFields/ThetaHeights](https://github.com/dan-blank/gln-compact/commits/main/AbcConjecture/NumberFields/ThetaHeights)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-30 | unused, 3,786 declarations | 88,421 → 34,008 $`\color{green}{\text{(−61.5\%)}}`$ | 4,196 → 1,659 $`\color{green}{\text{(−60.5\%)}}`$ |
| 2026-12-30 | unused, 785 declarations (AbcConjecture/NumberFields) | 34,008 → 34,076 $`\color{orange}{\text{(+0.2\%)}}`$ | 1,659 |
| 2026-12-30 | unused, 5,796 declarations (AbcConjecture/NumberFields) | 34,076 → 33,899 $`\color{green}{\text{(−0.5\%)}}`$ | 1,659 → 1,655 $`\color{green}{\text{(−0.2\%)}}`$ |
| 2026-12-31 | dedup: copied sets, 42 statements | 33,899 → 33,464 $`\color{green}{\text{(−1.3\%)}}`$ | 1,655 → 1,624 $`\color{green}{\text{(−1.9\%)}}`$ |
| 2026-12-31 | unused, 2,887 declarations (AbcConjecture) | 33,464 → 33,201 $`\color{green}{\text{(−0.8\%)}}`$ | 1,624 → 1,607 $`\color{green}{\text{(−1.0\%)}}`$ |

**[AbelianVarieties](https://github.com/dan-blank/gln-compact/commits/main/AbelianVarieties)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-30 | clear fixes, 865 edits (AbelianVarieties/IsogenyEstimate) | 355,115 → 354,702 $`\color{green}{\text{(−0.1\%)}}`$ | 25,262 |
| 2026-12-30 | assume: AbelianVarieties/IsogenyEstimate, 41 assumptions (AbelianVarieties/IsogenyEstimate) | 354,702 → 354,700 $`\color{green}{\text{(−0.001\%)}}`$ | 25,262 |
| 2026-12-30 | unused, 2,103 declarations (AbelianVarieties/IsogenyEstimate) | 354,700 → 325,054 $`\color{green}{\text{(−8.4\%)}}`$ | 25,262 → 23,545 $`\color{green}{\text{(−6.8\%)}}`$ |
| 2026-12-30 | unused, 461 declarations (AbelianVarieties/MumfordTate/ThetaModels) | 325,054 → 318,735 $`\color{green}{\text{(−1.9\%)}}`$ | 23,545 → 23,187 $`\color{green}{\text{(−1.5\%)}}`$ |
| 2026-12-30 | unused, 368 declarations (AbelianVarieties/IsogenyEstimate) | 318,735 → 314,488 $`\color{green}{\text{(−1.3\%)}}`$ | 23,187 → 22,936 $`\color{green}{\text{(−1.1\%)}}`$ |
| 2026-12-30 | unused, 1,211 declarations (AnabelianGeometry) | 314,488 → 309,642 $`\color{green}{\text{(−1.5\%)}}`$ | 22,936 → 22,656 $`\color{green}{\text{(−1.2\%)}}`$ |
| 2026-12-30 | unused, 5,796 declarations (AbcConjecture/NumberFields) | 309,642 → 309,580 $`\color{green}{\text{(−0.02\%)}}`$ | 22,656 |
| 2026-12-31 | drop: 21 folders, 41682 declarations | 309,580 → 280,504 $`\color{green}{\text{(−9.4\%)}}`$ | 22,656 → 20,198 $`\color{green}{\text{(−10.8\%)}}`$ |
| 2026-12-31 | dedup: copied sets, 42 statements | 280,504 → 280,476 $`\color{green}{\text{(−0.01\%)}}`$ | 20,198 → 20,196 $`\color{green}{\text{(−0.01\%)}}`$ |
| 2026-12-31 | unused, 2,507 declarations | 280,476 → 253,671 $`\color{green}{\text{(−9.6\%)}}`$ | 20,196 → 18,386 $`\color{green}{\text{(−9.0\%)}}`$ |

**[AbelianVarieties/IsogenyEstimate](https://github.com/dan-blank/gln-compact/commits/main/AbelianVarieties/IsogenyEstimate)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-30 | clear fixes, 865 edits | 43,350 → 42,937 $`\color{green}{\text{(−1.0\%)}}`$ | 2,469 |
| 2026-12-30 | assume: AbelianVarieties/IsogenyEstimate, 41 assumptions | 42,937 → 42,935 $`\color{green}{\text{(−0.005\%)}}`$ | 2,469 |
| 2026-12-30 | unused, 2,103 declarations | 42,935 → 13,289 $`\color{green}{\text{(−69.0\%)}}`$ | 2,469 → 752 $`\color{green}{\text{(−69.5\%)}}`$ |
| 2026-12-30 | unused, 368 declarations | 13,289 → 9,042 $`\color{green}{\text{(−32.0\%)}}`$ | 752 → 501 $`\color{green}{\text{(−33.4\%)}}`$ |
| 2026-12-31 | drop: 21 folders, 41682 declarations | 9,042 → 8,005 $`\color{green}{\text{(−11.5\%)}}`$ | 501 → 444 $`\color{green}{\text{(−11.4\%)}}`$ |
| 2026-12-31 | unused, 2,507 declarations (AbelianVarieties) | 8,005 → 430 $`\color{green}{\text{(−94.6\%)}}`$ | 444 → 6 $`\color{green}{\text{(−98.6\%)}}`$ |

**[AbelianVarieties/MumfordTate/ThetaModels](https://github.com/dan-blank/gln-compact/commits/main/AbelianVarieties/MumfordTate/ThetaModels)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-30 | unused, 461 declarations | 26,038 → 19,719 $`\color{green}{\text{(−24.3\%)}}`$ | 1,232 → 874 $`\color{green}{\text{(−29.1\%)}}`$ |
| 2026-12-31 | drop: 21 folders, 41682 declarations | 19,719 → 18,274 $`\color{green}{\text{(−7.3\%)}}`$ | 874 → 823 $`\color{green}{\text{(−5.8\%)}}`$ |
| 2026-12-31 | unused, 2,507 declarations (AbelianVarieties) | 18,274 → 18,244 $`\color{green}{\text{(−0.2\%)}}`$ | 823 → 821 $`\color{green}{\text{(−0.2\%)}}`$ |

**[AlgebraicGeometry](https://github.com/dan-blank/gln-compact/commits/main/AlgebraicGeometry)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-30 | clear fixes, 25,627 edits (AlgebraicGeometry/CurvesAndAbelianSchemes) | 880,912 → 873,309 $`\color{green}{\text{(−0.9\%)}}`$ | 49,292 |
| 2026-12-30 | unused, 4,948 declarations (AlgebraicGeometry/CurvesAndAbelianSchemes) | 873,309 → 828,694 $`\color{green}{\text{(−5.1\%)}}`$ | 49,292 → 44,793 $`\color{green}{\text{(−9.1\%)}}`$ |
| 2026-12-30 | duplicates, 1,350 statements (AlgebraicGeometry/CurvesAndAbelianSchemes) | 828,694 → 816,622 $`\color{green}{\text{(−1.5\%)}}`$ | 44,793 → 43,768 $`\color{green}{\text{(−2.3\%)}}`$ |
| 2026-12-31 | dedup: all folders, 3838 statements (AlgebraicGeometry/CurvesAndAbelianSchemes) | 816,622 → 771,901 $`\color{green}{\text{(−5.5\%)}}`$ | 43,768 → 40,941 $`\color{green}{\text{(−6.5\%)}}`$ |
| 2026-12-31 | dedup: copied sets, 42 statements | 771,901 → 771,684 $`\color{green}{\text{(−0.03\%)}}`$ | 40,941 → 40,933 $`\color{green}{\text{(−0.02\%)}}`$ |
| 2026-12-31 | unused, 2,612 declarations | 771,684 → 749,524 $`\color{green}{\text{(−2.9\%)}}`$ | 40,933 → 38,627 $`\color{green}{\text{(−5.6\%)}}`$ |

**[AlgebraicGeometry/CurvesAndAbelianSchemes](https://github.com/dan-blank/gln-compact/commits/main/AlgebraicGeometry/CurvesAndAbelianSchemes)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-30 | clear fixes, 25,627 edits | 736,644 → 729,041 $`\color{green}{\text{(−1.0\%)}}`$ | 41,493 |
| 2026-12-30 | unused, 4,948 declarations | 729,041 → 684,426 $`\color{green}{\text{(−6.1\%)}}`$ | 41,493 → 36,994 $`\color{green}{\text{(−10.8\%)}}`$ |
| 2026-12-30 | duplicates, 1,350 statements | 684,426 → 672,354 $`\color{green}{\text{(−1.8\%)}}`$ | 36,994 → 35,969 $`\color{green}{\text{(−2.8\%)}}`$ |
| 2026-12-31 | dedup: all folders, 3838 statements | 672,354 → 627,633 $`\color{green}{\text{(−6.7\%)}}`$ | 35,969 → 33,142 $`\color{green}{\text{(−7.9\%)}}`$ |
| 2026-12-31 | unused, 2,612 declarations (AlgebraicGeometry) | 627,633 → 615,031 $`\color{green}{\text{(−2.0\%)}}`$ | 33,142 → 31,668 $`\color{green}{\text{(−4.4\%)}}`$ |

**[AnabelianGeometry](https://github.com/dan-blank/gln-compact/commits/main/AnabelianGeometry)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-30 | clear fixes, 35 edits (AnabelianGeometry/HilbertianFields) | 3,822,743 → 3,822,739 $`\color{green}{\text{(−0.0001\%)}}`$ | 207,082 |
| 2026-12-30 | `simp only`, 176 calls (AnabelianGeometry/HilbertianFields) | 3,822,739 → 3,822,822 $`\color{orange}{\text{(+0.002\%)}}`$ | 207,082 |
| 2026-12-30 | unused, 1,211 declarations | 3,822,822 → 3,814,993 $`\color{green}{\text{(−0.2\%)}}`$ | 207,082 → 206,319 $`\color{green}{\text{(−0.4\%)}}`$ |
| 2026-12-31 | unused, 31,280 declarations (AnabelianGeometry/Foundations) | 3,814,993 → 3,385,594 $`\color{green}{\text{(−11.3\%)}}`$ | 206,319 → 187,997 $`\color{green}{\text{(−8.9\%)}}`$ |
| 2026-12-31 | unused, 14,443 declarations (AnabelianGeometry/Foundations) | 3,385,594 → 3,164,444 $`\color{green}{\text{(−6.5\%)}}`$ | 187,997 → 178,125 $`\color{green}{\text{(−5.3\%)}}`$ |
| 2026-12-31 | drop: 21 folders, 41682 declarations | 3,164,444 → 2,677,633 $`\color{green}{\text{(−15.4\%)}}`$ | 178,125 → 150,596 $`\color{green}{\text{(−15.5\%)}}`$ |
| 2026-12-31 | dedup: copied sets, 42 statements | 2,677,633 → 2,677,192 $`\color{green}{\text{(−0.02\%)}}`$ | 150,596 → 150,553 $`\color{green}{\text{(−0.03\%)}}`$ |
| 2026-12-31 | unused, 2,810 declarations | 2,677,192 → 2,655,839 $`\color{green}{\text{(−0.8\%)}}`$ | 150,553 → 149,202 $`\color{green}{\text{(−0.9\%)}}`$ |

**[AnabelianGeometry/Foundations](https://github.com/dan-blank/gln-compact/commits/main/AnabelianGeometry/Foundations)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-30 | unused, 1,211 declarations (AnabelianGeometry) | 1,196,703 → 1,196,693 $`\color{green}{\text{(−0.001\%)}}`$ | 55,659 → 55,656 $`\color{green}{\text{(−0.01\%)}}`$ |
| 2026-12-31 | unused, 31,280 declarations | 1,196,693 → 767,614 $`\color{green}{\text{(−35.9\%)}}`$ | 55,656 → 37,350 $`\color{green}{\text{(−32.9\%)}}`$ |
| 2026-12-31 | unused, 14,443 declarations | 767,614 → 546,464 $`\color{green}{\text{(−28.8\%)}}`$ | 37,350 → 27,478 $`\color{green}{\text{(−26.4\%)}}`$ |
| 2026-12-31 | drop: 21 folders, 41682 declarations | 546,464 → 546,460 $`\color{green}{\text{(−0.001\%)}}`$ | 27,478 |
| 2026-12-31 | unused, 2,810 declarations (AnabelianGeometry) | 546,460 → 542,262 $`\color{green}{\text{(−0.8\%)}}`$ | 27,478 → 27,372 $`\color{green}{\text{(−0.4\%)}}`$ |

**[AnabelianGeometry/HilbertianFields](https://github.com/dan-blank/gln-compact/commits/main/AnabelianGeometry/HilbertianFields)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-30 | clear fixes, 35 edits | 6,364 → 6,360 $`\color{green}{\text{(−0.1\%)}}`$ | 430 |
| 2026-12-30 | `simp only`, 176 calls | 6,360 → 6,443 $`\color{orange}{\text{(+1.3\%)}}`$ | 430 |
| 2026-12-30 | unused, 1,211 declarations (AnabelianGeometry) | 6,443 → 2,735 $`\color{green}{\text{(−57.6\%)}}`$ | 430 → 164 $`\color{green}{\text{(−61.9\%)}}`$ |
| 2026-12-31 | unused, 2,810 declarations (AnabelianGeometry) | 2,735 → 2,613 $`\color{green}{\text{(−4.5\%)}}`$ | 164 |

**[ArtinConjecture](https://github.com/dan-blank/gln-compact/commits/main/ArtinConjecture)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-31 | duplicates, 37 statements (ArtinConjecture/AllFieldsProofs) | 2,528,959 → 2,528,570 $`\color{green}{\text{(−0.02\%)}}`$ | 185,133 → 185,072 $`\color{green}{\text{(−0.03\%)}}`$ |
| 2026-12-31 | duplicates, 2,959 statements (ArtinConjecture/SolubleLayers) | 2,528,570 → 2,501,137 $`\color{green}{\text{(−1.1\%)}}`$ | 185,072 → 182,792 $`\color{green}{\text{(−1.2\%)}}`$ |
| 2026-12-31 | dedup: copied sets, 42 statements | 2,501,137 → 2,500,868 $`\color{green}{\text{(−0.01\%)}}`$ | 182,792 → 182,774 $`\color{green}{\text{(−0.01\%)}}`$ |
| 2026-12-31 | unused, 14,992 declarations | 2,500,868 → 2,367,184 $`\color{green}{\text{(−5.3\%)}}`$ | 182,774 → 173,065 $`\color{green}{\text{(−5.3\%)}}`$ |

**[ArtinConjecture/AllFieldsProofs](https://github.com/dan-blank/gln-compact/commits/main/ArtinConjecture/AllFieldsProofs)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-31 | duplicates, 37 statements | 449,907 → 449,518 $`\color{green}{\text{(−0.1\%)}}`$ | 26,062 → 26,001 $`\color{green}{\text{(−0.2\%)}}`$ |
| 2026-12-31 | duplicates, 2,959 statements (ArtinConjecture/SolubleLayers) | 449,518 → 449,524 $`\color{orange}{\text{(+0.001\%)}}`$ | 26,001 |
| 2026-12-31 | dedup: copied sets, 42 statements | 449,524 → 449,367 $`\color{green}{\text{(−0.03\%)}}`$ | 26,001 → 25,993 $`\color{green}{\text{(−0.03\%)}}`$ |
| 2026-12-31 | unused, 14,992 declarations (ArtinConjecture) | 449,367 → 429,444 $`\color{green}{\text{(−4.4\%)}}`$ | 25,993 → 24,658 $`\color{green}{\text{(−5.1\%)}}`$ |

**[ArtinConjecture/SolubleLayers](https://github.com/dan-blank/gln-compact/commits/main/ArtinConjecture/SolubleLayers)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-31 | duplicates, 2,959 statements | 496,581 → 469,130 $`\color{green}{\text{(−5.5\%)}}`$ | 44,994 → 42,714 $`\color{green}{\text{(−5.1\%)}}`$ |
| 2026-12-31 | unused, 14,992 declarations (ArtinConjecture) | 469,130 → 428,437 $`\color{green}{\text{(−8.7\%)}}`$ | 42,714 → 39,270 $`\color{green}{\text{(−8.1\%)}}`$ |

**[AutomorphicForms](https://github.com/dan-blank/gln-compact/commits/main/AutomorphicForms)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-31 | dedup: copied sets, 42 statements | 598,537 → 598,170 $`\color{green}{\text{(−0.1\%)}}`$ | 46,149 → 46,111 $`\color{green}{\text{(−0.1\%)}}`$ |
| 2026-12-31 | unused, 932 declarations | 598,170 → 591,620 $`\color{green}{\text{(−1.1\%)}}`$ | 46,111 → 45,407 $`\color{green}{\text{(−1.5\%)}}`$ |

**[ForMathlib](https://github.com/dan-blank/gln-compact/commits/main/ForMathlib)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-30 | clear fixes, 295 edits (ForMathlib/Compatibility) | 88,863 | 9,424 |
| 2026-12-31 | drop: 21 folders, 41682 declarations | 88,863 → 79,932 $`\color{green}{\text{(−10.1\%)}}`$ | 9,424 → 8,444 $`\color{green}{\text{(−10.4\%)}}`$ |
| 2026-12-31 | unused, 3,606 declarations | 79,932 → 52,990 $`\color{green}{\text{(−33.7\%)}}`$ | 8,444 → 5,190 $`\color{green}{\text{(−38.5\%)}}`$ |

**[ForMathlib/Compatibility](https://github.com/dan-blank/gln-compact/commits/main/ForMathlib/Compatibility)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-30 | clear fixes, 295 edits | 3,461 | 1,409 |
| 2026-12-31 | unused, 3,606 declarations (ForMathlib) | 3,461 → 1,039 $`\color{green}{\text{(−70.0\%)}}`$ | 1,409 → 257 $`\color{green}{\text{(−81.8\%)}}`$ |

**[Functoriality](https://github.com/dan-blank/gln-compact/commits/main/Functoriality)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-31 | dedup: copied sets, 42 statements | 2,455,518 → 2,455,404 $`\color{green}{\text{(−0.005\%)}}`$ | 173,567 → 173,558 $`\color{green}{\text{(−0.01\%)}}`$ |
| 2026-12-31 | unused, 20,356 declarations | 2,455,404 → 2,232,374 $`\color{green}{\text{(−9.1\%)}}`$ | 173,558 → 157,270 $`\color{green}{\text{(−9.4\%)}}`$ |

**[GaussianModel](https://github.com/dan-blank/gln-compact/commits/main/GaussianModel)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-30 | clear fixes, 43 edits | 2,914,985 → 2,914,942 $`\color{green}{\text{(−0.001\%)}}`$ | 305,730 |
| 2026-12-31 | drop: 21 folders, 41682 declarations | 2,914,942 → 2,912,960 $`\color{green}{\text{(−0.1\%)}}`$ | 305,730 → 305,570 $`\color{green}{\text{(−0.1\%)}}`$ |
| 2026-12-31 | unused, 13,645 declarations | 2,912,960 → 2,814,507 $`\color{green}{\text{(−3.4\%)}}`$ | 305,570 → 292,862 $`\color{green}{\text{(−4.2\%)}}`$ |

**[Motives](https://github.com/dan-blank/gln-compact/commits/main/Motives)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-31 | drop: 21 folders, 41682 declarations | 154,375 → 153,914 $`\color{green}{\text{(−0.3\%)}}`$ | 12,631 → 12,609 $`\color{green}{\text{(−0.2\%)}}`$ |
| 2026-12-31 | unused, 770 declarations | 153,914 → 149,290 $`\color{green}{\text{(−3.0\%)}}`$ | 12,609 → 11,921 $`\color{green}{\text{(−5.5\%)}}`$ |

**[PCurvature](https://github.com/dan-blank/gln-compact/commits/main/PCurvature)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-31 | unused, 156 declarations | 60,797 → 59,927 $`\color{green}{\text{(−1.4\%)}}`$ | 5,987 → 5,833 $`\color{green}{\text{(−2.6\%)}}`$ |

**[PadicHodgeTheory](https://github.com/dan-blank/gln-compact/commits/main/PadicHodgeTheory)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-31 | drop: 21 folders, 41682 declarations | 31,398 → 30,858 $`\color{green}{\text{(−1.7\%)}}`$ | 2,499 → 2,461 $`\color{green}{\text{(−1.5\%)}}`$ |
| 2026-12-31 | unused, 72 declarations | 30,858 → 30,063 $`\color{green}{\text{(−2.6\%)}}`$ | 2,461 → 2,397 $`\color{green}{\text{(−2.6\%)}}`$ |

**[Reciprocity](https://github.com/dan-blank/gln-compact/commits/main/Reciprocity)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-31 | unused, 5,428 declarations | 1,509,894 → 1,468,576 $`\color{green}{\text{(−2.7\%)}}`$ | 109,144 → 104,525 $`\color{green}{\text{(−4.2\%)}}`$ |

**[Results](https://github.com/dan-blank/gln-compact/commits/main/Results)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-31 | dedup: copied sets, 42 statements | 167,509 → 167,460 $`\color{green}{\text{(−0.03\%)}}`$ | 12,750 → 12,748 $`\color{green}{\text{(−0.02\%)}}`$ |
| 2026-12-31 | unused, 441 declarations | 167,460 → 165,446 $`\color{green}{\text{(−1.2\%)}}`$ | 12,748 → 12,597 $`\color{green}{\text{(−1.2\%)}}`$ |

**[ZilberPink](https://github.com/dan-blank/gln-compact/commits/main/ZilberPink)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-30 | unused, 2,103 declarations (AbelianVarieties/IsogenyEstimate) | 158,620 → 157,828 $`\color{green}{\text{(−0.5\%)}}`$ | 8,877 → 8,844 $`\color{green}{\text{(−0.4\%)}}`$ |
| 2026-12-30 | unused, 3,786 declarations (AbcConjecture/NumberFields/ThetaHeights) | 157,828 → 157,856 $`\color{orange}{\text{(+0.02\%)}}`$ | 8,844 |
| 2026-12-30 | unused, 2,317 declarations | 157,856 → 137,609 $`\color{green}{\text{(−12.8\%)}}`$ | 8,844 → 7,828 $`\color{green}{\text{(−11.5\%)}}`$ |
| 2026-12-30 | unused, 368 declarations (AbelianVarieties/IsogenyEstimate) | 137,609 → 137,608 $`\color{green}{\text{(−0.001\%)}}`$ | 7,828 |
| 2026-12-31 | drop: 21 folders, 41682 declarations | 137,608 → 128,586 $`\color{green}{\text{(−6.6\%)}}`$ | 7,828 → 7,534 $`\color{green}{\text{(−3.8\%)}}`$ |
| 2026-12-31 | dedup: copied sets, 42 statements | 128,586 → 127,860 $`\color{green}{\text{(−0.6\%)}}`$ | 7,534 → 7,457 $`\color{green}{\text{(−1.0\%)}}`$ |
| 2026-12-31 | unused, 3,231 declarations | 127,860 → 86,563 $`\color{green}{\text{(−32.3\%)}}`$ | 7,457 → 5,219 $`\color{green}{\text{(−30.0\%)}}`$ |

The `simp only` steps make the text longer on purpose, by 83 lines so far: a call that names its lemmas is more stable when a library changes, and shows what the step rests on.

</details>

<!-- progress: end -->

The original readme is below:

----

12/25/66–12/25/26,\
anonymous,\
Langlands reciprocity, Ramanujan, Selberg, etc. for $\mathrm{GL}_n$ over number fields, algebraicity of $\lambda = 1/4$ Maass forms, grand Riemann, Riemann and automorphy for motives, Fontaine–Mazur for abelian varieties, etc. may be found in [`Challenge.lean`](Challenge.lean). Eclectic fun, too: cusp forms as covers, and play with anabelian reciprocity.
