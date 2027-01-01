# gln-compact

<!-- state: start (the first two lines of this box are written by a script) -->

> [!WARNING]
> **Work in progress: so far compiled only with a [patched Lean](tools/lean/README.md), and not yet as a whole.**
> On 1 January 2027 it compiled all 5,753 files with a new text without error. 64,926 more files are unchanged but rest on these; they still have to be compiled again, and until then some of them may fail. The official Lean has not compiled everything yet and has the last word, see [what has been checked](#what-has-been-checked-and-by-what). The statements of the main theorems in `Challenge.lean` are unchanged.
> To use the state from before the newest deletions and merges, take [`ec580892f`](https://github.com/dan-blank/gln-compact/tree/ec580892ff9b222f2777914647dccde668fc3b7a).

<!-- red: start -->
<details><summary><b>80 unchanged files are known to fail at the moment</b></summary>

Their imports now bring in more than before, or a helper they name is gone. We found them by trying samples, so there are more: of 300 unchanged files drawn at random, none failed; of the 889 whose imports grew most, 79 failed. All of them will be repaired with the compile of the remaining files.

- `AnabelianGeometry/ProPGrothendieckConjecture/AbsoluteGenusZero/CyclotomicCharacter/`: `Determinant.lean`
- `AutomorphicForms/GeneralLinear/NumberFields/AutomorphicForms/Examples/`: `UEigenvector.lean`
- `AutomorphicForms/GeneralLinear/NumberFields/AutomorphicForms/MaassNewformsLeastEigenvalue/`: `AdelicLevel.lean`, `CharacterParity.lean`, `ClassicalBijection.lean`
- `AutomorphicForms/GeneralLinear/NumberFields/LFunctions/CompletionsAndLevels/`: `AdelicLevelFunctions.lean`, `AdelicMaassForm.lean`
- `AutomorphicForms/GeneralLinear/NumberFields/LFunctions/DeligneLanglandsConstants/`: `RankOne.lean`
- `AutomorphicForms/GeneralLinear/NumberFields/LFunctions/GodementJacquet/`: `LocalModel.lean`, `QuotientByLFactor.lean`, `ShellSeries.lean`
- `AutomorphicForms/GeneralLinear/NumberFields/LFunctions/GodementJacquetLocalEquation/`: `BlockIntegration.lean`, `CellEquation.lean`, `JacquetFunctionals.lean`, `ReductionToBalls.lean`, `ZetaIntegralProducts.lean`
- `AutomorphicForms/GeneralLinear/NumberFields/LFunctions/RankinSelbergGlobal/`: `ArchimedeanColumnIntegral.lean`, `ArchimedeanVectors.lean`, `FactorisedWhittakerFunctions.lean`, `GlobalEquation.lean`, `GlobalEquationSide.lean`, `PartialCoefficientTower.lean`, `PoissonPureTensorIntegrals.lean`, `PoissonSummation.lean`, `PrescribedLocalComponents.lean`, `RootExchange.lean`, `RootExchangeColumns.lean`, `RootExchangeCosets.lean`, `RootExchangeStep.lean`
- `AutomorphicForms/GeneralLinear/NumberFields/LFunctions/RankinSelbergPairs/`: `CellIntegral.lean`, `Cells.lean`, `ChangeOfVariables.lean`, `GodementJacquetIntegrals.lean`, `LocalLemmas.lean`, `LocalisedDatum.lean`, `Monomials.lean`, `RightInvariance.lean`
- `AutomorphicForms/GeneralLinear/NumberFields/LFunctions/RootNumber/`: `DeepTwistZetaIntegral.lean`, `FunctionalEquationConstants.lean`, `GaussIntegralPower.lean`, `LocalEquationUniqueness.lean`, `SignAtInfinity.lean`, `TwoSides.lean`, `UnitIdeles.lean`
- `AutomorphicForms/GeneralLinear/NumberFields/LocalFields/Completions/`: `ArtinMap.lean`
- `AutomorphicForms/GeneralLinear/NumberFields/PadicGroups/AdmissibleRepresentations/`: `TwistsAndTensorProducts.lean`
- `AutomorphicForms/GeneralLinear/NumberFields/PadicGroups/BlockMatrices/`: `ParabolicSubgroups.lean`
- `AutomorphicForms/GeneralLinear/NumberFields/PadicGroups/CuspidalSupport/`: `BlockNorms.lean`, `ConstantTerm.lean`, `LowerBlock.lean`, `MatrixIntegrals.lean`, `MiddleTerm.lean`, `RankinSelbergShells.lean`, `RootExchange.lean`, `ShellSplitting.lean`, `StandardJacquetStep.lean`
- `AutomorphicForms/GeneralLinear/NumberFields/PadicGroups/LanglandsClassification/`: `BigCell.lean`, `ContragredientPairing.lean`, `ExponentsInStages.lean`, `FlathLemma.lean`, `GeometricLemma.lean`
- `AutomorphicForms/GeneralLinear/NumberFields/PadicGroups/LocalLanglandsBijection/`: `InducedFamily.lean`, `InertiaTimesSU2.lean`, `SeparatedSlopes.lean`, `SlopesAndTwists.lean`
- `AutomorphicForms/GeneralLinear/NumberFields/PadicGroups/LocalLanglandsCorollaries/`: `AdditiveCharacterGodementJacquet.lean`, `FirstBlockZetaIntegrals.lean`, `HeredityGenericInduction.lean`, `HereditySections.lean`, `MaximalCompactRestriction.lean`
- `AutomorphicForms/GeneralLinear/NumberFields/PadicGroups/LocalLanglandsCorrespondence/`: `SteinbergGL2.lean`, `TransportOfZetaIntegrals.lean`
- `AutomorphicForms/GeneralLinear/NumberFields/PadicGroups/ParabolicInduction/`: `EntireFamilies.lean`, `FrobeniusReciprocity.lean`, `HeckeOperatorLiftsKey.lean`
- `AutomorphicForms/GeneralLinear/NumberFields/PadicGroups/WhittakerModels/`: `PoincareSeriesLemmas.lean`
- `AutomorphicForms/GeneralLinear/NumberFields/RealGroups/InfinitePlaces/`: `BoundedMatrixCoefficient.lean`, `DenseTranslates.lean`, `EigenformInClass.lean`
- `AutomorphicForms/GeneralLinear/NumberFields/Statements/Representations/`: `Forms.lean`

</details>
<!-- red: end -->

<!-- state: end -->

This is a modified version of [constantterm/gln](https://github.com/constantterm/gln), starting from commit `9924a353b` (29 December 2026, tag `original`). The original is a large Lean 4 proof about Langlands reciprocity for $\mathrm{GL}_n$ over number fields and results around it; its own readme is [at the end](#original-readme).

The aim is to make the proof smaller and easier to read without changing its main theorems in `Challenge.lean`: unused and repeated declarations are removed, and results that [Mathlib](https://mathlib.org/), [TauCeti](https://taucetiproject.org/) or other libraries already have are cited from there. So far about 30% of the code is gone, see [Progress](#progress).

Since building the thing is quite compute heavy (see https://math.mit.edu/%7Edrew/gln/ for more details), I currently don't plan to merge potential contributions, sorry! I treat this repo mostly as a test bed for a static analysis tool I am currently working on. That tool and its helpers are here too and may be useful for other Lean projects, see [Tools](#tools).

Like the original, it is licensed under the Apache License 2.0; see [`LICENSE`](LICENSE).

Parts of this repository correspond to earlier published work, among it Anthropic's [Fermat's Last Theorem in Lean 4](https://github.com/anthropics/fermats-last-theorem) and, through it, the FLT project and Mathlib; see [`NOTICE`](NOTICE) and [`ATTRIBUTION.md`](ATTRIBUTION.md).

**LLM Disclaimer:** The changes in this repo are produced using static analysis and LLMs. This README was written partially by me and parts of it were generated by LLM and then edited by me. The following text and most of the text in this repo is LLM-generated.

<!-- progress: start (this part is written by a script) -->

## Progress

So far 4,992,039 code lines fewer (−30.5%) than in the original. Worked on: 15 of 15 folders.

| Folder | Files | Code lines | Tokens | Theorems | Compiled |
|:--|--:|--:|--:|--:|:--:|
| **All** | −32.5%<br><sub>129k&nbsp;→&nbsp;87.4k</sub> | −30.5%<br><sub>16.4M&nbsp;→&nbsp;11.4M</sub> | −31.3%<br><sub>310M&nbsp;→&nbsp;213M</sub> | −29.1%<br><sub>1.20M&nbsp;→&nbsp;850k</sub> | ⚠️&nbsp;19% |
| [AbcConjecture](AbcConjecture) | −22.5%<br><sub>5,183&nbsp;→&nbsp;4,019</sub> | −28.2%<br><sub>615k&nbsp;→&nbsp;442k</sub> | −27.5%<br><sub>10.2M&nbsp;→&nbsp;7.42M</sub> | −20.5%<br><sub>45.6k&nbsp;→&nbsp;36.3k</sub> | ⚠️&nbsp;63% |
| [AbelianVarieties](AbelianVarieties) | −25.1%<br><sub>2,470&nbsp;→&nbsp;1,849</sub> | −32.9%<br><sub>355k&nbsp;→&nbsp;238k</sub> | −29.0%<br><sub>6.90M&nbsp;→&nbsp;4.90M</sub> | −29.8%<br><sub>25.3k&nbsp;→&nbsp;17.7k</sub> | ⚠️&nbsp;47% |
| [AlgebraicGeometry](AlgebraicGeometry) | −11.1%<br><sub>2,747&nbsp;→&nbsp;2,442</sub> | −21.0%<br><sub>881k&nbsp;→&nbsp;696k</sub> | −21.9%<br><sub>12.0M&nbsp;→&nbsp;9.37M</sub> | −25.1%<br><sub>49.3k&nbsp;→&nbsp;36.9k</sub> | ⚠️&nbsp;55% |
| [AnabelianGeometry](AnabelianGeometry) | −45.8%<br><sub>42.8k&nbsp;→&nbsp;23.2k</sub> | −45.0%<br><sub>3.82M&nbsp;→&nbsp;2.10M</sub> | −46.6%<br><sub>66.8M&nbsp;→&nbsp;35.7M</sub> | −41.7%<br><sub>207k&nbsp;→&nbsp;121k</sub> | ⚠️&nbsp;22% |
| [ArtinConjecture](ArtinConjecture) | −29.8%<br><sub>24.7k&nbsp;→&nbsp;17.3k</sub> | −30.6%<br><sub>2.53M&nbsp;→&nbsp;1.75M</sub> | −29.5%<br><sub>48.9M&nbsp;→&nbsp;34.5M</sub> | −28.9%<br><sub>185k&nbsp;→&nbsp;132k</sub> | ⚠️&nbsp;11% |
| [AutomorphicForms](AutomorphicForms) | −10.9%<br><sub>7,839&nbsp;→&nbsp;6,987</sub> | −12.3%<br><sub>599k&nbsp;→&nbsp;525k</sub> | −12.9%<br><sub>11.7M&nbsp;→&nbsp;10.2M</sub> | −11.9%<br><sub>46.1k&nbsp;→&nbsp;40.7k</sub> | ⚠️&nbsp;15% |
| [ForMathlib](ForMathlib) | −30.1%<br><sub>767&nbsp;→&nbsp;536</sub> | −46.0%<br><sub>88.9k&nbsp;→&nbsp;48.0k</sub> | −49.2%<br><sub>1.40M&nbsp;→&nbsp;709k</sub> | −49.4%<br><sub>9,424&nbsp;→&nbsp;4,769</sub> | ⚠️&nbsp;30% |
| [Functoriality](Functoriality) | −17.0%<br><sub>6,318&nbsp;→&nbsp;5,246</sub> | −23.8%<br><sub>2.46M&nbsp;→&nbsp;1.87M</sub> | −23.7%<br><sub>42.8M&nbsp;→&nbsp;32.7M</sub> | −22.3%<br><sub>174k&nbsp;→&nbsp;135k</sub> | ⚠️&nbsp;7% |
| [GaussianModel](GaussianModel) | −38.7%<br><sub>26.9k&nbsp;→&nbsp;16.5k</sub> | −40.4%<br><sub>2.91M&nbsp;→&nbsp;1.74M</sub> | −40.9%<br><sub>71.6M&nbsp;→&nbsp;42.3M</sub> | −39.9%<br><sub>306k&nbsp;→&nbsp;184k</sub> | ⚠️&nbsp;8% |
| [Motives](Motives) | −1.2%<br><sub>1,235&nbsp;→&nbsp;1,220</sub> | −3.7%<br><sub>154k&nbsp;→&nbsp;149k</sub> | −3.6%<br><sub>2.94M&nbsp;→&nbsp;2.83M</sub> | −5.8%<br><sub>12.6k&nbsp;→&nbsp;11.9k</sub> | ⚠️&nbsp;26% |
| [PCurvature](PCurvature) | −0.8%<br><sub>659&nbsp;→&nbsp;654</sub> | −1.5%<br><sub>60.8k&nbsp;→&nbsp;59.9k</sub> | −1.6%<br><sub>1.23M&nbsp;→&nbsp;1.21M</sub> | −2.7%<br><sub>5,987&nbsp;→&nbsp;5,827</sub> | ⚠️&nbsp;80% |
| [PadicHodgeTheory](PadicHodgeTheory) | −1.9%<br><sub>160&nbsp;→&nbsp;157</sub> | −4.4%<br><sub>31.4k&nbsp;→&nbsp;30.0k</sub> | −4.4%<br><sub>543k&nbsp;→&nbsp;519k</sub> | −4.1%<br><sub>2,499&nbsp;→&nbsp;2,396</sub> | ⚠️&nbsp;51% |
| [Reciprocity](Reciprocity) | −2.1%<br><sub>5,016&nbsp;→&nbsp;4,912</sub> | −3.7%<br><sub>1.51M&nbsp;→&nbsp;1.45M</sub> | −3.3%<br><sub>25.8M&nbsp;→&nbsp;25.0M</sub> | −4.3%<br><sub>109k&nbsp;→&nbsp;104k</sub> | ⚠️&nbsp;9% |
| [Results](Results) | −0.7%<br><sub>1,742&nbsp;→&nbsp;1,729</sub> | −2.4%<br><sub>168k&nbsp;→&nbsp;163k</sub> | −1.4%<br><sub>3.41M&nbsp;→&nbsp;3.37M</sub> | −1.2%<br><sub>12.8k&nbsp;→&nbsp;12.6k</sub> | ⚠️&nbsp;15% |
| [ZilberPink](ZilberPink) | −31.6%<br><sub>939&nbsp;→&nbsp;642</sub> | −46.8%<br><sub>159k&nbsp;→&nbsp;84.4k</sub> | −45.3%<br><sub>2.70M&nbsp;→&nbsp;1.48M</sub> | −41.7%<br><sub>8,877&nbsp;→&nbsp;5,171</sub> | ⚠️&nbsp;71% |
| Challenge.lean | same<br><sub>1</sub> | same<br><sub>26.2k</sub> | same<br><sub>480k</sub> | same<br><sub>448</sub> |  |

Code lines: without blank lines (1,300,813, in the original 1,832,537) and comment lines (187, in the original 1). Tokens: each name, number, string, bracket and operator counts as one; comments do not count. Theorems: `theorem` and `lemma`, private ones too. Compiled: see [what has been checked](#what-has-been-checked-and-by-what).

More detail: [with sub-folders](docs/folders.md), [history, folder by folder](docs/history.md).

<!-- progress: end -->

## What has been checked, and by what

- **Statements:** the main theorems and the definitions they use are in `Challenge.lean`. Its text is the same as in the original.
- **Edits:** everything else may change. Scripts and LLMs make the changes, so a change counts only if it compiles.
- **Patched Lean:** in between we compile with [Lean 4.34.1 plus 22 later changes by Lean's developers](tools/lean/README.md), because it is faster. Some of these changes are in the kernel, and it counts fewer heartbeats, so the official Lean has the last word. Newest run (1 January 2027): all 5,753 files with a new text, without error; where they use an unchanged file, its older result was taken. 64,926 of the 87,414 files are still to be compiled again, and 16,735 rest on nothing that changed.
- **Sample:** the official Lean compiled 520 files (0.5%) of our run of 1 January 2027 again, on top of the patched Lean's output for the files they import. They were drawn at random, with a larger share of kinds more likely to fail. All passed, and all 16,053 declarations compared were the same.
- **Still to come:** the official Lean compiles everything, and [comparator](https://github.com/leanprover/comparator) compares the main theorems with `Challenge.lean` and checks their axioms. Until then you have to trust the patched Lean and [our lists of what it compiled](docs/compiled).

Marks in the tables: ✓ = every file compiled by the official Lean; ⚠️✓ = every file compiled, but some or all only by the patched one; ⚠️ 96% = that share of the files; — = none. A script counts them: a file loses its mark when it or anything it imports changes. `Challenge.lean` has no mark, because its proofs are left open on purpose.

## Tools

- **[Remove unused and repeated declarations](tools/README.md):** finds them, edits by fixed rules, compiles, and puts back what fails. There is a [small example to try](tools/README.md#try-it).
- **[Faster compiles with a patched Lean](tools/lean/README.md#faster-compiles-with-a-patched-lean):** Lean 4.34.1 with 22 later changes by Lean's own developers, for work in between. With two settings it saved 21% and 27% of the processor time in two tests of 30 files each. During our compiles with it we also record which names Lean looks up, which tells us which files a deletion can affect. The recorder is a [part of the builder](tools/README.md#how-it-works), not of the patch, and also works with the official Lean.

These are research tools for x86-64 Linux and Lean 4.34.1. Their result counts only once the official Lean has compiled it; for this repo that is still to come. More: [what we learnt and what did not work](tools/README.md#what-we-learnt), [limits](tools/README.md#limits).

## Roadmap

| Step | State |
|:--|:--|
| Delete unused code | nearly done |
| Compile everything once | done, with the patched Lean |
| Merge repeated code | started |
| Move to a newer Lean | later |
| Cite Mathlib and Tau Ceti instead of proving again | first few done |
| Final build with the official Lean | last |

## Original readme

12/25/66–12/25/26,\
anonymous,\
Langlands reciprocity, Ramanujan, Selberg, etc. for $\mathrm{GL}_n$ over number fields, algebraicity of $\lambda = 1/4$ Maass forms, grand Riemann, Riemann and automorphy for motives, Fontaine–Mazur for abelian varieties, etc. may be found in [`Challenge.lean`](Challenge.lean). Eclectic fun, too: cusp forms as covers, and play with anabelian reciprocity.

