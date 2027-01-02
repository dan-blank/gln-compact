# History, folder by folder

[Back to the README](../README.md#progress)

Steps: clear fixes (deprecated names, unused `simp` arguments, tactics without effect, imports not needed, and the like); unused (declarations that nothing uses are deleted); repairs (what an earlier step broke is put right); assumptions (assumptions that a proof does not need are deleted); duplicates (equal statements are kept once); general (a general version replaces its special cases); `simp only` (`simp` calls name the lemmas they use).

**Several folders**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-30 | clear fixes, 35 edits (AnabelianGeometry/HilbertianFields) | 16,369,609 → 16,369,605 (−0.00002%) | 1,199,619 |
| 2026-12-30 | clear fixes, 865 edits (AbelianVarieties/IsogenyEstimate) | 16,369,605 → 16,369,192 (−0.003%) | 1,199,619 |
| 2026-12-30 | `simp only`, 176 calls (AnabelianGeometry/HilbertianFields) | 16,369,192 → 16,369,275 (+0.001%) | 1,199,619 |
| 2026-12-30 | clear fixes, 25,627 edits (AlgebraicGeometry/CurvesAndAbelianSchemes) | 16,369,275 → 16,361,672 (−0.05%) | 1,199,619 |
| 2026-12-30 | clear fixes, 43 edits (GaussianModel) | 16,361,672 → 16,361,629 (−0.0003%) | 1,199,619 |
| 2026-12-30 | clear fixes, 295 edits (ForMathlib/Compatibility) | 16,361,629 | 1,199,619 |
| 2026-12-30 | unused, 4,948 declarations (AlgebraicGeometry/CurvesAndAbelianSchemes) | 16,361,629 → 16,317,014 (−0.3%) | 1,199,619 → 1,195,120 (−0.4%) |
| 2026-12-30 | assumptions, 41 assumptions (AbelianVarieties/IsogenyEstimate) | 16,317,014 → 16,317,012 (−0.00001%) | 1,195,120 |
| 2026-12-30 | unused, 2,103 declarations (AbelianVarieties/IsogenyEstimate) | 16,317,012 → 16,286,574 (−0.2%) | 1,195,120 → 1,193,370 (−0.1%) |
| 2026-12-30 | unused, 461 declarations (AbelianVarieties/MumfordTate/ThetaModels) | 16,286,574 → 16,280,255 (−0.04%) | 1,193,370 → 1,193,012 (−0.03%) |
| 2026-12-30 | duplicates, 1,350 statements (AlgebraicGeometry/CurvesAndAbelianSchemes) | 16,280,255 → 16,268,183 (−0.1%) | 1,193,012 → 1,191,987 (−0.1%) |
| 2026-12-30 | unused, 3,786 declarations (AbcConjecture/NumberFields/ThetaHeights) | 16,268,183 → 16,213,798 (−0.3%) | 1,191,987 → 1,189,450 (−0.2%) |
| 2026-12-30 | unused, 2,317 declarations (ZilberPink) | 16,213,798 → 16,193,551 (−0.1%) | 1,189,450 → 1,188,434 (−0.1%) |
| 2026-12-30 | unused, 785 declarations (AbcConjecture/NumberFields) | 16,193,551 → 16,181,506 (−0.1%) | 1,188,434 → 1,187,958 (−0.04%) |
| 2026-12-30 | unused, 368 declarations (AbelianVarieties/IsogenyEstimate) | 16,181,506 → 16,177,258 (−0.03%) | 1,187,958 → 1,187,707 (−0.02%) |
| 2026-12-30 | unused, 1,211 declarations (AnabelianGeometry) | 16,177,258 → 16,164,583 (−0.1%) | 1,187,707 → 1,186,664 (−0.1%) |
| 2026-12-30 | unused, 5,796 declarations (AbcConjecture/NumberFields) | 16,164,583 → 16,098,679 (−0.4%) | 1,186,664 → 1,183,108 (−0.3%) |
| 2026-12-31 | duplicates, 37 statements (ArtinConjecture/AllFieldsProofs) | 16,098,679 → 16,098,290 (−0.002%) | 1,183,108 → 1,183,047 (−0.01%) |
| 2026-12-31 | unused, 31,280 declarations (AnabelianGeometry/Foundations) | 16,098,290 → 15,668,891 (−2.7%) | 1,183,047 → 1,164,725 (−1.5%) |
| 2026-12-31 | unused, 14,443 declarations (AnabelianGeometry/Foundations) | 15,668,891 → 15,447,741 (−1.4%) | 1,164,725 → 1,154,853 (−0.8%) |
| 2026-12-31 | unused, 41,682 declarations (21 folders) | 15,447,741 → 14,910,918 (−3.5%) | 1,154,853 → 1,123,372 (−2.7%) |
| 2026-12-31 | duplicates, 2,959 statements (ArtinConjecture/SolubleLayers) | 14,910,918 → 14,883,485 (−0.2%) | 1,123,372 → 1,121,092 (−0.2%) |
| 2026-12-31 | duplicates, 3,838 statements (all folders) | 14,883,485 → 14,838,764 (−0.3%) | 1,121,092 → 1,118,265 (−0.3%) |
| 2026-12-31 | duplicates, 42 statements (copied sets) | 14,838,764 → 14,835,814 (−0.02%) | 1,118,265 → 1,117,984 (−0.03%) |
| 2026-12-31 | unused, 2,887 declarations (AbcConjecture) | 14,835,814 → 14,805,741 (−0.2%) | 1,117,984 → 1,115,937 (−0.2%) |
| 2026-12-31 | unused, 2,507 declarations (AbelianVarieties) | 14,805,741 → 14,778,936 (−0.2%) | 1,115,937 → 1,114,127 (−0.2%) |
| 2026-12-31 | unused, 2,612 declarations (AlgebraicGeometry) | 14,778,936 → 14,756,776 (−0.1%) | 1,114,127 → 1,111,821 (−0.2%) |
| 2026-12-31 | unused, 2,810 declarations (AnabelianGeometry) | 14,756,776 → 14,735,423 (−0.1%) | 1,111,821 → 1,110,470 (−0.1%) |
| 2026-12-31 | unused, 14,992 declarations (ArtinConjecture) | 14,735,423 → 14,601,739 (−0.9%) | 1,110,470 → 1,100,761 (−0.9%) |
| 2026-12-31 | unused, 932 declarations (AutomorphicForms) | 14,601,739 → 14,595,189 (−0.04%) | 1,100,761 → 1,100,057 (−0.1%) |
| 2026-12-31 | unused, 3,606 declarations (ForMathlib) | 14,595,189 → 14,568,247 (−0.2%) | 1,100,057 → 1,096,803 (−0.3%) |
| 2026-12-31 | unused, 20,356 declarations (Functoriality) | 14,568,247 → 14,345,217 (−1.5%) | 1,096,803 → 1,080,515 (−1.5%) |
| 2026-12-31 | unused, 13,645 declarations (GaussianModel) | 14,345,217 → 14,246,764 (−0.7%) | 1,080,515 → 1,067,807 (−1.2%) |
| 2026-12-31 | unused, 770 declarations (Motives) | 14,246,764 → 14,242,140 (−0.03%) | 1,067,807 → 1,067,119 (−0.1%) |
| 2026-12-31 | unused, 156 declarations (PCurvature) | 14,242,140 → 14,241,270 (−0.01%) | 1,067,119 → 1,066,965 (−0.01%) |
| 2026-12-31 | unused, 72 declarations (PadicHodgeTheory) | 14,241,270 → 14,240,475 (−0.01%) | 1,066,965 → 1,066,901 (−0.01%) |
| 2026-12-31 | unused, 5,428 declarations (Reciprocity) | 14,240,475 → 14,199,157 (−0.3%) | 1,066,901 → 1,062,282 (−0.4%) |
| 2026-12-31 | unused, 441 declarations (Results) | 14,199,157 → 14,197,143 (−0.01%) | 1,062,282 → 1,062,131 (−0.01%) |
| 2026-12-31 | unused, 3,231 declarations (ZilberPink) | 14,197,143 → 14,155,846 (−0.3%) | 1,062,131 → 1,059,893 (−0.2%) |
| 2026-12-31 | repairs (13 files of the merge of copied sets (da72c8180)) | 14,155,846 → 14,156,392 (+0.004%) | 1,059,893 → 1,059,939 (+0.004%) |
| 2026-12-31 | repairs (a deriving line left without its declaration) | 14,156,392 → 14,156,391 (−0.00001%) | 1,059,939 |
| 2026-12-31 | InvariantMeasures: Mea_Cut for every prime | 14,156,391 → 14,156,366 (−0.0002%) | 1,059,939 → 1,059,937 (−0.0002%) |
| 2026-12-31 | unused (declarations that nothing uses) | 14,156,366 → 13,882,017 (−1.9%) | 1,059,937 → 1,039,519 (−1.9%) |
| 2026-12-31 | unused, cut at the import lines (what only the part without users needs) | 13,882,017 → 13,178,393 (−5.1%) | 1,039,519 → 972,402 (−6.5%) |
| 2026-12-31 | unused (second names that nothing uses) | 13,178,393 → 13,151,061 (−0.2%) | 972,402 |
| 2026-12-31 | imports: the old load order again | 13,151,061 → 13,152,219 (+0.01%) | 972,402 |
| 2026-12-31 | repairs (two files that earlier deletions broke) | 13,152,219 → 13,152,197 (−0.0002%) | 972,402 |
| 2026-12-31 | clean: 72,038 lines without effect removed | 13,152,197 → 13,080,159 (−0.5%) | 972,402 |
| 2026-12-31 | repairs (278 options back that an earlier clean-up took away) | 13,080,159 → 13,080,437 (+0.002%) | 972,402 |
| 2026-12-31 | library: 13 declarations that Mathlib already has or that only served them | 13,080,437 → 13,080,206 (−0.002%) | 972,402 → 972,393 (−0.001%) |
| 2026-12-31 | clean: 42 files without a declaration removed | 13,080,206 → 13,079,957 (−0.002%) | 972,393 → 972,391 (−0.0002%) |
| 2026-12-31 | unused (1,448 declarations that nothing uses) | 13,079,957 → 13,067,963 (−0.1%) | 972,391 → 971,372 (−0.1%) |
| 2026-12-31 | unused (641 lines without effect) | 13,067,963 → 13,067,322 (−0.005%) | 971,372 |
| 2027-01-01 | unused (727 option lines without need) | 13,067,322 → 13,066,595 (−0.01%) | 971,372 |
| 2027-01-01 | repairs, so that an instance stays out of 1,744 files (a merged lemma is taken from a lower file) | 13,066,595 → 13,066,579 (−0.0001%) | 971,372 → 971,371 (−0.0001%) |
| 2027-01-01 | repairs, Lean uses them without a word in the text (three instances without a name are back) | 13,066,579 → 13,066,612 (+0.0003%) | 971,371 → 971,374 (+0.0003%) |
| 2027-01-01 | repairs, its importer takes its imports (a file left without declarations goes) | 13,066,612 → 13,066,599 (−0.0001%) | 971,374 |
| 2027-01-01 | clear fixes, an import moved, so that instances load in the old order (ArtinConjecture/SolubleLayers/ClassicalTheorems/Foundations/ClassFieldTheory) | 13,066,599 | 971,374 |
| 2027-01-01 | clear fixes, `open` lines added for names that will be found another way (AnabelianGeometry) | 13,066,599 → 13,066,609 (+0.0001%) | 971,374 |
| 2027-01-01 | general, a Frobenius eigenvalue bound from the Weil bound for curves (AnabelianGeometry) | 13,066,609 → 12,847,819 (−1.7%) | 971,374 → 959,335 (−1.2%) |
| 2027-01-01 | general, marked group levels proved directly by finite p-groups (AnabelianGeometry) | 12,847,819 → 12,732,246 (−0.9%) | 959,335 → 952,029 (−0.8%) |
| 2027-01-01 | general, rank-two forms from the theorems for rank three and up (4 folders) | 12,732,246 → 12,448,730 (−2.2%) | 952,029 → 924,150 (−2.9%) |
| 2027-01-01 | duplicates, the Ramanujan bound is proved once (2 folders) | 12,448,730 → 12,414,352 (−0.3%) | 924,150 → 920,081 (−0.4%) |
| 2027-01-01 | general, soluble and Galois cases from the theorem for every number field (2 folders) | 12,414,352 → 11,857,488 (−4.5%) | 920,081 → 882,311 (−4.1%) |
| 2027-01-01 | general, good reduction over Q from the theorem for every number field (2 folders) | 11,857,488 → 11,841,137 (−0.1%) | 882,311 → 881,500 (−0.1%) |
| 2027-01-01 | general, four branch point proofs from the general tower (AnabelianGeometry) | 11,841,137 → 11,791,265 (−0.4%) | 881,500 → 879,045 (−0.3%) |
| 2027-01-01 | general, closed surface groups as a case of open parts of inertia (AnabelianGeometry) | 11,791,265 → 11,767,623 (−0.2%) | 879,045 → 877,883 (−0.1%) |
| 2027-01-01 | general, half-integral exponents from the Ramanujan clause (2 folders) | 11,767,623 → 11,730,941 (−0.3%) | 877,883 → 875,424 (−0.3%) |
| 2027-01-01 | general, the weak Satake bound from the Ramanujan clause (2 folders) | 11,730,941 → 11,728,454 (−0.02%) | 875,424 → 875,258 (−0.02%) |
| 2027-01-01 | general, degree shifting at split primes from the unramified theorem (Functoriality/SmallRank) | 11,728,454 → 11,728,486 (+0.0003%) | 875,258 |
| 2027-01-01 | general, rank-two Galois statements proved without hypotheses (Functoriality/SmallRank) | 11,728,486 → 11,695,239 (−0.3%) | 875,258 → 872,884 (−0.3%) |
| 2027-01-01 | unused, parts of theorems that no proof reads (7 folders) | 11,695,239 → 11,574,592 (−1.0%) | 872,884 → 865,785 (−0.8%) |
| 2027-01-01 | duplicates, cyclic base change is proved once (AutomorphicForms/GeneralLinear/NumberFields/Statements/Complements) | 11,574,592 → 11,574,594 (+0.00002%) | 865,785 |
| 2027-01-01 | general, base change from totally real fields as a special case (Functoriality/SmallRank) | 11,574,594 → 11,573,021 (−0.01%) | 865,785 → 865,708 (−0.01%) |
| 2027-01-01 | unused, files that hold nothing in use (6 folders) | 11,573,021 → 11,551,709 (−0.2%) | 865,708 → 863,881 (−0.2%) |
| 2027-01-01 | general, small cases use the general theorem (7 folders) | 11,551,709 → 11,548,640 (−0.03%) | 863,881 → 863,733 (−0.02%) |
| 2027-01-01 | clear fixes, `open` lines of namespaces that are gone (6 folders) | 11,548,640 → 11,548,629 (−0.0001%) | 863,733 |
| 2027-01-01 | clear fixes, `attribute [-x]` lines without need (AlgebraicGeometry/CurvesAndAbelianSchemes) | 11,548,629 → 11,537,812 (−0.1%) | 863,733 |
| 2027-01-01 | unused, declarations that nothing needs (13 folders) | 11,537,812 → 11,386,761 (−1.3%) | 863,733 → 850,658 (−1.5%) |
| 2027-01-01 | clear fixes, command lines without effect (11 folders) | 11,386,761 → 11,380,984 (−0.1%) | 850,658 → 850,648 (−0.001%) |
| 2027-01-01 | duplicates, the existence of Taylor-Wiles systems is proved once (Functoriality/SmallRank) | 11,380,984 → 11,377,572 (−0.03%) | 850,648 → 850,381 (−0.03%) |
| 2027-01-01 | repairs (two heavy import lines nobody uses go) | 11,377,572 → 11,377,570 (−0.00002%) | 850,381 |
| 2027-01-01 | repairs, mod, up and down of RamanujanSelberg are protected, so they clash with nothing above (tr) | 11,377,570 | 850,381 |
| 2027-01-01 | repairs (an instance for every commutative subgroup is scoped; it made searches above run out of time) | 11,377,570 | 850,381 |
| 2027-01-01 | repairs (cj written out at its 17 places) | 11,377,570 | 850,381 |
| 2027-01-02 | repairs, which it does not use; 100 files above it load about 26,500 modules less (CompletionZeros no longer imports EveryPlace.Theorem) | 11,377,570 → 11,377,569 (−0.00001%) | 850,381 |
| 2027-01-02 | repairs, since a heavier import brings a second default one (inductions over a tensor product name Mathlib's principle) | 11,377,569 | 850,381 |
| 2027-01-02 | general, so these two cases go (UsesOnly: a sight is never moved by flow or act) | 11,377,569 → 11,377,560 (−0.0001%) | 850,381 |
| 2027-01-02 | general, so these two cases go (IsLegLineHeight: a sight is never moved by flow or act) | 11,377,560 → 11,377,549 (−0.0001%) | 850,381 |
| 2027-01-02 | general, so these two cases go (Atlas.Knows: the zero map and sums are never used) | 11,377,549 → 11,377,527 (−0.0002%) | 850,381 |
| 2027-01-02 | general, so this case goes (Thick: no module is shown thick as an extension) | 11,377,527 → 11,377,515 (−0.0001%) | 850,381 |
| 2027-01-02 | unused (steps of proofs that the finished proof does not read) | 11,377,515 → 11,367,065 (−0.1%) | 850,381 |
| 2027-01-02 | repairs (Three continuity proofs are written as terms: `fun_prop` ran out of time on multiplication in `GLv`) | 11,367,065 | 850,381 |
| 2027-01-02 | repairs, so they no longer replace the product instance in files that do not open their namespaces (The two Borel instances on matrices over a local field are scoped) | 11,367,065 → 11,367,067 (+0.00002%) | 850,381 |
| 2027-01-02 | repairs (The lift to a Taylor-Wiles prime passes the weaker residual condition that the shared statement now asks for) | 11,367,067 | 850,381 |
| 2027-01-02 | repairs, for any countable ring R; the four copies for number fields and the later copy for rings go. The copies for fields made every such search look for a field structure on the adeles (One instance says that `GL n R` is countable) | 11,367,067 → 11,367,058 (−0.0001%) | 850,381 |
| 2027-01-02 | repairs, so its statements on matrix integrals mean what they meant before (The file on finite extensions opens the scope of the Borel instance on matrices over a local field) | 11,367,058 → 11,367,059 (+0.00001%) | 850,381 |
| 2027-01-02 | repairs, so that norms on the infinite adeles use the instance from Mathlib again (Six files switch off the `Fintype` instances for real and complex places that newer imports bring in) | 11,367,059 → 11,367,065 (+0.0001%) | 850,381 |

**[AbcConjecture](https://github.com/dan-blank/gln-compact/commits/main/AbcConjecture)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-30 | unused, 3,786 declarations (AbcConjecture/NumberFields/ThetaHeights) | 615,215 → 560,802 (−8.8%) | 45,644 → 43,107 (−5.6%) |
| 2026-12-30 | unused, 785 declarations (AbcConjecture/NumberFields) | 560,802 → 548,757 (−2.1%) | 43,107 → 42,631 (−1.1%) |
| 2026-12-30 | unused, 5,796 declarations (AbcConjecture/NumberFields) | 548,757 → 482,915 (−12.0%) | 42,631 → 39,075 (−8.3%) |
| 2026-12-31 | duplicates, 42 statements (copied sets) | 482,915 → 482,176 (−0.2%) | 39,075 → 38,991 (−0.2%) |
| 2026-12-31 | unused, 2,887 declarations | 482,176 → 452,103 (−6.2%) | 38,991 → 36,944 (−5.2%) |
| 2026-12-31 | repairs (13 files of the merge of copied sets (da72c8180)) | 452,103 → 452,355 (+0.1%) | 36,944 → 36,959 (+0.04%) |
| 2026-12-31 | repairs (a deriving line left without its declaration) | 452,355 → 452,354 (−0.0002%) | 36,959 |
| 2026-12-31 | unused (declarations that nothing uses) | 452,354 → 443,761 (−1.9%) | 36,959 → 36,316 (−1.7%) |
| 2026-12-31 | imports: the old load order again | 443,761 → 443,837 (+0.02%) | 36,316 |
| 2026-12-31 | clean: 72,038 lines without effect removed | 443,837 → 443,231 (−0.1%) | 36,316 |
| 2026-12-31 | clean: 42 files without a declaration removed | 443,231 → 443,227 (−0.001%) | 36,316 |
| 2026-12-31 | unused (1,448 declarations that nothing uses) | 443,227 → 443,190 (−0.01%) | 36,316 |
| 2027-01-01 | general, small cases use the general theorem (7 folders) | 443,190 → 442,664 (−0.1%) | 36,316 → 36,303 (−0.04%) |
| 2027-01-01 | unused, declarations that nothing needs (13 folders) | 442,664 → 441,949 (−0.2%) | 36,303 → 36,281 (−0.1%) |
| 2027-01-01 | clear fixes, command lines without effect (11 folders) | 441,949 → 441,939 (−0.002%) | 36,281 |
| 2027-01-02 | unused (steps of proofs that the finished proof does not read) | 441,939 → 441,247 (−0.2%) | 36,281 |

**[AbcConjecture/NumberFields](https://github.com/dan-blank/gln-compact/commits/main/AbcConjecture/NumberFields)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-30 | unused, 3,786 declarations (AbcConjecture/NumberFields/ThetaHeights) | 378,702 → 324,289 (−14.4%) | 20,000 → 17,463 (−12.7%) |
| 2026-12-30 | unused, 785 declarations | 324,289 → 312,244 (−3.7%) | 17,463 → 16,987 (−2.7%) |
| 2026-12-30 | unused, 5,796 declarations | 312,244 → 246,402 (−21.1%) | 16,987 → 13,431 (−20.9%) |
| 2026-12-31 | duplicates, 42 statements (copied sets) | 246,402 → 245,663 (−0.3%) | 13,431 → 13,347 (−0.6%) |
| 2026-12-31 | unused, 2,887 declarations (AbcConjecture) | 245,663 → 227,497 (−7.4%) | 13,347 → 12,283 (−8.0%) |
| 2026-12-31 | repairs (13 files of the merge of copied sets (da72c8180)) | 227,497 → 227,749 (+0.1%) | 12,283 → 12,298 (+0.1%) |
| 2026-12-31 | repairs (a deriving line left without its declaration) | 227,749 → 227,748 (−0.0004%) | 12,298 |
| 2026-12-31 | unused (declarations that nothing uses) | 227,748 → 224,907 (−1.2%) | 12,298 → 12,236 (−0.5%) |
| 2026-12-31 | imports: the old load order again | 224,907 → 224,946 (+0.02%) | 12,236 |
| 2026-12-31 | clean: 72,038 lines without effect removed | 224,946 → 224,893 (−0.02%) | 12,236 |
| 2026-12-31 | clean: 42 files without a declaration removed | 224,893 → 224,889 (−0.002%) | 12,236 |
| 2026-12-31 | unused (1,448 declarations that nothing uses) | 224,889 → 224,861 (−0.01%) | 12,236 |
| 2027-01-01 | general, small cases use the general theorem (7 folders) | 224,861 → 224,356 (−0.2%) | 12,236 → 12,223 (−0.1%) |
| 2027-01-01 | unused, declarations that nothing needs (13 folders) | 224,356 → 224,055 (−0.1%) | 12,223 → 12,220 (−0.02%) |
| 2027-01-01 | clear fixes, command lines without effect (11 folders) | 224,055 → 224,047 (−0.004%) | 12,220 |
| 2027-01-02 | unused (steps of proofs that the finished proof does not read) | 224,047 → 223,506 (−0.2%) | 12,220 |

**[AbcConjecture/NumberFields/SharpDiscriminant/StateDescent](https://github.com/dan-blank/gln-compact/commits/main/AbcConjecture/NumberFields/SharpDiscriminant/StateDescent)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-30 | unused, 785 declarations (AbcConjecture/NumberFields) | 2,004 → 500 (−75.0%) | 109 → 27 (−75.2%) |
| 2026-12-30 | unused, 5,796 declarations (AbcConjecture/NumberFields) | 500 → 374 (−25.2%) | 27 → 26 (−3.7%) |
| 2026-12-31 | unused, 2,887 declarations (AbcConjecture) | 374 → 295 (−21.1%) | 26 → 23 (−11.5%) |
| 2026-12-31 | repairs (a deriving line left without its declaration) | 295 → 294 (−0.3%) | 23 |

**[AbcConjecture/NumberFields/ThetaHeights](https://github.com/dan-blank/gln-compact/commits/main/AbcConjecture/NumberFields/ThetaHeights)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-30 | unused, 3,786 declarations | 88,421 → 34,008 (−61.5%) | 4,196 → 1,659 (−60.5%) |
| 2026-12-30 | unused, 785 declarations (AbcConjecture/NumberFields) | 34,008 → 34,076 (+0.2%) | 1,659 |
| 2026-12-30 | unused, 5,796 declarations (AbcConjecture/NumberFields) | 34,076 → 33,899 (−0.5%) | 1,659 → 1,655 (−0.2%) |
| 2026-12-31 | duplicates, 42 statements (copied sets) | 33,899 → 33,464 (−1.3%) | 1,655 → 1,624 (−1.9%) |
| 2026-12-31 | unused, 2,887 declarations (AbcConjecture) | 33,464 → 33,201 (−0.8%) | 1,624 → 1,607 (−1.0%) |
| 2026-12-31 | repairs (13 files of the merge of copied sets (da72c8180)) | 33,201 → 33,453 (+0.8%) | 1,607 → 1,622 (+0.9%) |
| 2026-12-31 | unused (declarations that nothing uses) | 33,453 → 33,345 (−0.3%) | 1,622 → 1,621 (−0.1%) |
| 2026-12-31 | clean: 72,038 lines without effect removed | 33,345 → 33,341 (−0.01%) | 1,621 |
| 2027-01-02 | unused (steps of proofs that the finished proof does not read) | 33,341 → 33,260 (−0.2%) | 1,621 |

**[AbelianVarieties](https://github.com/dan-blank/gln-compact/commits/main/AbelianVarieties)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-30 | clear fixes, 865 edits (AbelianVarieties/IsogenyEstimate) | 355,115 → 354,702 (−0.1%) | 25,262 |
| 2026-12-30 | assumptions, 41 assumptions (AbelianVarieties/IsogenyEstimate) | 354,702 → 354,700 (−0.001%) | 25,262 |
| 2026-12-30 | unused, 2,103 declarations (AbelianVarieties/IsogenyEstimate) | 354,700 → 325,054 (−8.4%) | 25,262 → 23,545 (−6.8%) |
| 2026-12-30 | unused, 461 declarations (AbelianVarieties/MumfordTate/ThetaModels) | 325,054 → 318,735 (−1.9%) | 23,545 → 23,187 (−1.5%) |
| 2026-12-30 | unused, 368 declarations (AbelianVarieties/IsogenyEstimate) | 318,735 → 314,488 (−1.3%) | 23,187 → 22,936 (−1.1%) |
| 2026-12-30 | unused, 1,211 declarations (AnabelianGeometry) | 314,488 → 309,642 (−1.5%) | 22,936 → 22,656 (−1.2%) |
| 2026-12-30 | unused, 5,796 declarations (AbcConjecture/NumberFields) | 309,642 → 309,580 (−0.02%) | 22,656 |
| 2026-12-31 | unused, 41,682 declarations (21 folders) | 309,580 → 280,504 (−9.4%) | 22,656 → 20,198 (−10.8%) |
| 2026-12-31 | duplicates, 42 statements (copied sets) | 280,504 → 280,476 (−0.01%) | 20,198 → 20,196 (−0.01%) |
| 2026-12-31 | unused, 2,507 declarations | 280,476 → 253,671 (−9.6%) | 20,196 → 18,386 (−9.0%) |
| 2026-12-31 | repairs (13 files of the merge of copied sets (da72c8180)) | 253,671 | 18,386 |
| 2026-12-31 | unused (declarations that nothing uses) | 253,671 → 241,705 (−4.7%) | 18,386 → 17,855 (−2.9%) |
| 2026-12-31 | imports: the old load order again | 241,705 → 241,720 (+0.01%) | 17,855 |
| 2026-12-31 | clean: 72,038 lines without effect removed | 241,720 → 241,416 (−0.1%) | 17,855 |
| 2026-12-31 | clean: 42 files without a declaration removed | 241,416 → 241,410 (−0.002%) | 17,855 |
| 2026-12-31 | unused (1,448 declarations that nothing uses) | 241,410 → 241,289 (−0.1%) | 17,855 → 17,854 (−0.01%) |
| 2027-01-01 | general, small cases use the general theorem (7 folders) | 241,289 → 241,259 (−0.01%) | 17,854 |
| 2027-01-01 | unused, declarations that nothing needs (13 folders) | 241,259 → 238,424 (−1.2%) | 17,854 → 17,739 (−0.6%) |
| 2027-01-01 | clear fixes, command lines without effect (11 folders) | 238,424 → 238,412 (−0.01%) | 17,739 |
| 2027-01-02 | unused (steps of proofs that the finished proof does not read) | 238,412 → 238,138 (−0.1%) | 17,739 |

**[AbelianVarieties/IsogenyEstimate](https://github.com/dan-blank/gln-compact/commits/main/AbelianVarieties/IsogenyEstimate)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-30 | clear fixes, 865 edits | 43,350 → 42,937 (−1.0%) | 2,469 |
| 2026-12-30 | assumptions, 41 assumptions | 42,937 → 42,935 (−0.005%) | 2,469 |
| 2026-12-30 | unused, 2,103 declarations | 42,935 → 13,289 (−69.0%) | 2,469 → 752 (−69.5%) |
| 2026-12-30 | unused, 368 declarations | 13,289 → 9,042 (−32.0%) | 752 → 501 (−33.4%) |
| 2026-12-31 | unused, 41,682 declarations (21 folders) | 9,042 → 8,005 (−11.5%) | 501 → 444 (−11.4%) |
| 2026-12-31 | unused, 2,507 declarations (AbelianVarieties) | 8,005 → 430 (−94.6%) | 444 → 6 (−98.6%) |
| 2026-12-31 | unused (declarations that nothing uses) | 430 → 141 (−67.2%) | 6 → 0 (−100.0%) |
| 2026-12-31 | clean: 72,038 lines without effect removed | 141 → 120 (−14.9%) | 0 |
| 2026-12-31 | unused (1,448 declarations that nothing uses) | 120 → 99 (−17.5%) | 0 |

**[AbelianVarieties/MumfordTate/ThetaModels](https://github.com/dan-blank/gln-compact/commits/main/AbelianVarieties/MumfordTate/ThetaModels)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-30 | unused, 461 declarations | 26,038 → 19,719 (−24.3%) | 1,232 → 874 (−29.1%) |
| 2026-12-31 | unused, 41,682 declarations (21 folders) | 19,719 → 18,274 (−7.3%) | 874 → 823 (−5.8%) |
| 2026-12-31 | unused, 2,507 declarations (AbelianVarieties) | 18,274 → 18,244 (−0.2%) | 823 → 821 (−0.2%) |
| 2026-12-31 | imports: the old load order again | 18,244 → 18,248 (+0.02%) | 821 |
| 2026-12-31 | clean: 72,038 lines without effect removed | 18,248 → 18,194 (−0.3%) | 821 |
| 2027-01-01 | general, small cases use the general theorem (7 folders) | 18,194 → 18,164 (−0.2%) | 821 |
| 2027-01-01 | unused, declarations that nothing needs (13 folders) | 18,164 → 15,377 (−15.3%) | 821 → 706 (−14.0%) |
| 2027-01-01 | clear fixes, command lines without effect (11 folders) | 15,377 → 15,373 (−0.03%) | 706 |
| 2027-01-02 | unused (steps of proofs that the finished proof does not read) | 15,373 → 15,366 (−0.05%) | 706 |

**[AlgebraicGeometry](https://github.com/dan-blank/gln-compact/commits/main/AlgebraicGeometry)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-30 | clear fixes, 25,627 edits (AlgebraicGeometry/CurvesAndAbelianSchemes) | 880,912 → 873,309 (−0.9%) | 49,292 |
| 2026-12-30 | unused, 4,948 declarations (AlgebraicGeometry/CurvesAndAbelianSchemes) | 873,309 → 828,694 (−5.1%) | 49,292 → 44,793 (−9.1%) |
| 2026-12-30 | duplicates, 1,350 statements (AlgebraicGeometry/CurvesAndAbelianSchemes) | 828,694 → 816,622 (−1.5%) | 44,793 → 43,768 (−2.3%) |
| 2026-12-31 | duplicates, 3,838 statements (all folders) | 816,622 → 771,901 (−5.5%) | 43,768 → 40,941 (−6.5%) |
| 2026-12-31 | duplicates, 42 statements (copied sets) | 771,901 → 771,684 (−0.03%) | 40,941 → 40,933 (−0.02%) |
| 2026-12-31 | unused, 2,612 declarations | 771,684 → 749,524 (−2.9%) | 40,933 → 38,627 (−5.6%) |
| 2026-12-31 | unused (declarations that nothing uses) | 749,524 → 745,364 (−0.6%) | 38,627 → 38,416 (−0.5%) |
| 2026-12-31 | unused, cut at the import lines (what only the part without users needs) | 745,364 → 745,329 (−0.005%) | 38,416 → 38,408 (−0.02%) |
| 2026-12-31 | unused (second names that nothing uses) | 745,329 → 744,728 (−0.1%) | 38,408 |
| 2026-12-31 | imports: the old load order again | 744,728 → 744,748 (+0.003%) | 38,408 |
| 2026-12-31 | clean: 72,038 lines without effect removed | 744,748 → 732,319 (−1.7%) | 38,408 |
| 2026-12-31 | library: 13 declarations that Mathlib already has or that only served them | 732,319 → 732,100 (−0.03%) | 38,408 → 38,401 (−0.02%) |
| 2026-12-31 | clean: 42 files without a declaration removed | 732,100 → 732,044 (−0.01%) | 38,401 → 38,399 (−0.01%) |
| 2026-12-31 | unused (1,448 declarations that nothing uses) | 732,044 → 731,983 (−0.01%) | 38,399 → 38,392 (−0.02%) |
| 2027-01-01 | unused (727 option lines without need) | 731,983 → 731,505 (−0.1%) | 38,392 |
| 2027-01-01 | repairs, so that an instance stays out of 1,744 files (a merged lemma is taken from a lower file) | 731,505 → 731,489 (−0.002%) | 38,392 → 38,391 (−0.003%) |
| 2027-01-01 | general, good reduction over Q from the theorem for every number field (2 folders) | 731,489 → 715,081 (−2.2%) | 38,391 → 37,576 (−2.1%) |
| 2027-01-01 | unused, parts of theorems that no proof reads (7 folders) | 715,081 → 709,735 (−0.7%) | 37,576 → 37,148 (−1.1%) |
| 2027-01-01 | unused, files that hold nothing in use (6 folders) | 709,735 → 709,588 (−0.02%) | 37,148 → 37,141 (−0.02%) |
| 2027-01-01 | general, small cases use the general theorem (7 folders) | 709,588 → 709,465 (−0.02%) | 37,141 → 37,134 (−0.02%) |
| 2027-01-01 | clear fixes, `open` lines of namespaces that are gone (6 folders) | 709,465 → 709,464 (−0.0001%) | 37,134 |
| 2027-01-01 | clear fixes, `attribute [-x]` lines without need (AlgebraicGeometry/CurvesAndAbelianSchemes) | 709,464 → 698,647 (−1.5%) | 37,134 |
| 2027-01-01 | unused, declarations that nothing needs (13 folders) | 698,647 → 695,666 (−0.4%) | 37,134 → 36,925 (−0.6%) |
| 2027-01-01 | clear fixes, command lines without effect (11 folders) | 695,666 → 695,593 (−0.01%) | 36,925 |
| 2027-01-02 | unused (steps of proofs that the finished proof does not read) | 695,593 → 694,871 (−0.1%) | 36,925 |

**[AlgebraicGeometry/CurvesAndAbelianSchemes](https://github.com/dan-blank/gln-compact/commits/main/AlgebraicGeometry/CurvesAndAbelianSchemes)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-30 | clear fixes, 25,627 edits | 736,644 → 729,041 (−1.0%) | 41,493 |
| 2026-12-30 | unused, 4,948 declarations | 729,041 → 684,426 (−6.1%) | 41,493 → 36,994 (−10.8%) |
| 2026-12-30 | duplicates, 1,350 statements | 684,426 → 672,354 (−1.8%) | 36,994 → 35,969 (−2.8%) |
| 2026-12-31 | duplicates, 3,838 statements (all folders) | 672,354 → 627,633 (−6.7%) | 35,969 → 33,142 (−7.9%) |
| 2026-12-31 | unused, 2,612 declarations (AlgebraicGeometry) | 627,633 → 615,031 (−2.0%) | 33,142 → 31,668 (−4.4%) |
| 2026-12-31 | unused (declarations that nothing uses) | 615,031 → 610,892 (−0.7%) | 31,668 → 31,457 (−0.7%) |
| 2026-12-31 | unused, cut at the import lines (what only the part without users needs) | 610,892 → 610,857 (−0.01%) | 31,457 → 31,449 (−0.03%) |
| 2026-12-31 | unused (second names that nothing uses) | 610,857 → 610,256 (−0.1%) | 31,449 |
| 2026-12-31 | imports: the old load order again | 610,256 → 610,275 (+0.003%) | 31,449 |
| 2026-12-31 | clean: 72,038 lines without effect removed | 610,275 → 597,914 (−2.0%) | 31,449 |
| 2026-12-31 | library: 13 declarations that Mathlib already has or that only served them | 597,914 → 597,695 (−0.04%) | 31,449 → 31,442 (−0.02%) |
| 2026-12-31 | clean: 42 files without a declaration removed | 597,695 → 597,639 (−0.01%) | 31,442 → 31,440 (−0.01%) |
| 2026-12-31 | unused (1,448 declarations that nothing uses) | 597,639 → 597,578 (−0.01%) | 31,440 → 31,433 (−0.02%) |
| 2027-01-01 | unused (727 option lines without need) | 597,578 → 597,100 (−0.1%) | 31,433 |
| 2027-01-01 | repairs, so that an instance stays out of 1,744 files (a merged lemma is taken from a lower file) | 597,100 → 597,084 (−0.003%) | 31,433 → 31,432 (−0.003%) |
| 2027-01-01 | general, good reduction over Q from the theorem for every number field (2 folders) | 597,084 → 580,676 (−2.7%) | 31,432 → 30,617 (−2.6%) |
| 2027-01-01 | unused, parts of theorems that no proof reads (7 folders) | 580,676 → 575,330 (−0.9%) | 30,617 → 30,189 (−1.4%) |
| 2027-01-01 | unused, files that hold nothing in use (6 folders) | 575,330 → 575,183 (−0.03%) | 30,189 → 30,182 (−0.02%) |
| 2027-01-01 | general, small cases use the general theorem (7 folders) | 575,183 → 575,060 (−0.02%) | 30,182 → 30,175 (−0.02%) |
| 2027-01-01 | clear fixes, `open` lines of namespaces that are gone (6 folders) | 575,060 → 575,059 (−0.0002%) | 30,175 |
| 2027-01-01 | clear fixes, `attribute [-x]` lines without need | 575,059 → 564,242 (−1.9%) | 30,175 |
| 2027-01-01 | unused, declarations that nothing needs (13 folders) | 564,242 → 561,261 (−0.5%) | 30,175 → 29,966 (−0.7%) |
| 2027-01-01 | clear fixes, command lines without effect (11 folders) | 561,261 → 561,188 (−0.01%) | 29,966 |
| 2027-01-02 | unused (steps of proofs that the finished proof does not read) | 561,188 → 560,488 (−0.1%) | 29,966 |

**[AnabelianGeometry](https://github.com/dan-blank/gln-compact/commits/main/AnabelianGeometry)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-30 | clear fixes, 35 edits (AnabelianGeometry/HilbertianFields) | 3,822,743 → 3,822,739 (−0.0001%) | 207,082 |
| 2026-12-30 | `simp only`, 176 calls (AnabelianGeometry/HilbertianFields) | 3,822,739 → 3,822,822 (+0.002%) | 207,082 |
| 2026-12-30 | unused, 1,211 declarations | 3,822,822 → 3,814,993 (−0.2%) | 207,082 → 206,319 (−0.4%) |
| 2026-12-31 | unused, 31,280 declarations (AnabelianGeometry/Foundations) | 3,814,993 → 3,385,594 (−11.3%) | 206,319 → 187,997 (−8.9%) |
| 2026-12-31 | unused, 14,443 declarations (AnabelianGeometry/Foundations) | 3,385,594 → 3,164,444 (−6.5%) | 187,997 → 178,125 (−5.3%) |
| 2026-12-31 | unused, 41,682 declarations (21 folders) | 3,164,444 → 2,677,633 (−15.4%) | 178,125 → 150,596 (−15.5%) |
| 2026-12-31 | duplicates, 42 statements (copied sets) | 2,677,633 → 2,677,192 (−0.02%) | 150,596 → 150,553 (−0.03%) |
| 2026-12-31 | unused, 2,810 declarations | 2,677,192 → 2,655,839 (−0.8%) | 150,553 → 149,202 (−0.9%) |
| 2026-12-31 | repairs (13 files of the merge of copied sets (da72c8180)) | 2,655,839 | 149,202 |
| 2026-12-31 | InvariantMeasures: Mea_Cut for every prime | 2,655,839 → 2,655,814 (−0.001%) | 149,202 → 149,200 (−0.001%) |
| 2026-12-31 | unused (declarations that nothing uses) | 2,655,814 → 2,628,971 (−1.0%) | 149,200 → 148,150 (−0.7%) |
| 2026-12-31 | unused (second names that nothing uses) | 2,628,971 → 2,602,744 (−1.0%) | 148,150 |
| 2026-12-31 | imports: the old load order again | 2,602,744 → 2,603,449 (+0.03%) | 148,150 |
| 2026-12-31 | clean: 72,038 lines without effect removed | 2,603,449 → 2,592,920 (−0.4%) | 148,150 |
| 2026-12-31 | clean: 42 files without a declaration removed | 2,592,920 → 2,592,907 (−0.001%) | 148,150 |
| 2026-12-31 | unused (1,448 declarations that nothing uses) | 2,592,907 → 2,588,273 (−0.2%) | 148,150 → 147,933 (−0.1%) |
| 2026-12-31 | unused (641 lines without effect) | 2,588,273 → 2,588,240 (−0.001%) | 147,933 |
| 2027-01-01 | unused (727 option lines without need) | 2,588,240 → 2,588,153 (−0.003%) | 147,933 |
| 2027-01-01 | clear fixes, `open` lines added for names that will be found another way | 2,588,153 → 2,588,163 (+0.0004%) | 147,933 |
| 2027-01-01 | general, a Frobenius eigenvalue bound from the Weil bound for curves | 2,588,163 → 2,369,373 (−8.5%) | 147,933 → 135,894 (−8.1%) |
| 2027-01-01 | general, marked group levels proved directly by finite p-groups | 2,369,373 → 2,253,800 (−4.9%) | 135,894 → 128,588 (−5.4%) |
| 2027-01-01 | general, four branch point proofs from the general tower | 2,253,800 → 2,203,928 (−2.2%) | 128,588 → 126,133 (−1.9%) |
| 2027-01-01 | general, closed surface groups as a case of open parts of inertia | 2,203,928 → 2,180,286 (−1.1%) | 126,133 → 124,971 (−0.9%) |
| 2027-01-01 | unused, parts of theorems that no proof reads (7 folders) | 2,180,286 → 2,137,878 (−1.9%) | 124,971 → 122,897 (−1.7%) |
| 2027-01-01 | unused, files that hold nothing in use (6 folders) | 2,137,878 → 2,137,858 (−0.001%) | 122,897 → 122,859 (−0.03%) |
| 2027-01-01 | general, small cases use the general theorem (7 folders) | 2,137,858 → 2,136,902 (−0.04%) | 122,859 → 122,793 (−0.1%) |
| 2027-01-01 | clear fixes, `open` lines of namespaces that are gone (6 folders) | 2,136,902 → 2,136,910 (+0.0004%) | 122,793 |
| 2027-01-01 | unused, declarations that nothing needs (13 folders) | 2,136,910 → 2,105,744 (−1.5%) | 122,793 → 120,829 (−1.6%) |
| 2027-01-01 | clear fixes, command lines without effect (11 folders) | 2,105,744 → 2,100,936 (−0.2%) | 120,829 → 120,819 (−0.01%) |
| 2027-01-02 | unused (steps of proofs that the finished proof does not read) | 2,100,936 → 2,099,250 (−0.1%) | 120,819 |

**[AnabelianGeometry/AbsoluteGrothendieckConjecture/Splitting](https://github.com/dan-blank/gln-compact/commits/main/AnabelianGeometry/AbsoluteGrothendieckConjecture/Splitting)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-31 | unused, 41,682 declarations (21 folders) | 14,462 → 14,369 (−0.6%) | 886 → 863 (−2.6%) |
| 2026-12-31 | InvariantMeasures: Mea_Cut for every prime | 14,369 → 14,344 (−0.2%) | 863 → 861 (−0.2%) |
| 2026-12-31 | clean: 72,038 lines without effect removed | 14,344 → 14,324 (−0.1%) | 861 |
| 2027-01-01 | general, marked group levels proved directly by finite p-groups (AnabelianGeometry) | 14,324 → 1,301 (−90.9%) | 861 → 71 (−91.8%) |
| 2027-01-01 | clear fixes, `open` lines of namespaces that are gone (6 folders) | 1,301 → 1,300 (−0.1%) | 71 |
| 2027-01-01 | unused, declarations that nothing needs (13 folders) | 1,300 → 1,182 (−9.1%) | 71 → 65 (−8.5%) |
| 2027-01-02 | unused (steps of proofs that the finished proof does not read) | 1,182 → 1,181 (−0.1%) | 65 |

**[AnabelianGeometry/Foundations](https://github.com/dan-blank/gln-compact/commits/main/AnabelianGeometry/Foundations)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-30 | unused, 1,211 declarations (AnabelianGeometry) | 1,196,703 → 1,196,693 (−0.001%) | 55,659 → 55,656 (−0.01%) |
| 2026-12-31 | unused, 31,280 declarations | 1,196,693 → 767,614 (−35.9%) | 55,656 → 37,350 (−32.9%) |
| 2026-12-31 | unused, 14,443 declarations | 767,614 → 546,464 (−28.8%) | 37,350 → 27,478 (−26.4%) |
| 2026-12-31 | unused, 41,682 declarations (21 folders) | 546,464 → 546,460 (−0.001%) | 27,478 |
| 2026-12-31 | unused, 2,810 declarations (AnabelianGeometry) | 546,460 → 542,262 (−0.8%) | 27,478 → 27,372 (−0.4%) |
| 2026-12-31 | unused (declarations that nothing uses) | 542,262 → 536,455 (−1.1%) | 27,372 → 27,203 (−0.6%) |
| 2026-12-31 | imports: the old load order again | 536,455 → 536,489 (+0.01%) | 27,203 |
| 2026-12-31 | clean: 72,038 lines without effect removed | 536,489 → 536,291 (−0.04%) | 27,203 |
| 2026-12-31 | unused (1,448 declarations that nothing uses) | 536,291 → 536,289 (−0.0004%) | 27,203 |
| 2026-12-31 | unused (641 lines without effect) | 536,289 → 536,277 (−0.002%) | 27,203 |
| 2027-01-01 | unused (727 option lines without need) | 536,277 → 536,240 (−0.01%) | 27,203 |
| 2027-01-01 | general, a Frobenius eigenvalue bound from the Weil bound for curves (AnabelianGeometry) | 536,240 → 318,442 (−40.6%) | 27,203 → 15,216 (−44.1%) |
| 2027-01-01 | unused, parts of theorems that no proof reads (7 folders) | 318,442 → 313,411 (−1.6%) | 15,216 → 15,059 (−1.0%) |
| 2027-01-01 | unused, files that hold nothing in use (6 folders) | 313,411 → 311,770 (−0.5%) | 15,059 → 15,030 (−0.2%) |
| 2027-01-01 | general, small cases use the general theorem (7 folders) | 311,770 → 310,838 (−0.3%) | 15,030 → 14,985 (−0.3%) |
| 2027-01-01 | clear fixes, `open` lines of namespaces that are gone (6 folders) | 310,838 → 310,834 (−0.001%) | 14,985 |
| 2027-01-01 | unused, declarations that nothing needs (13 folders) | 310,834 → 305,743 (−1.6%) | 14,985 → 14,714 (−1.8%) |
| 2027-01-01 | clear fixes, command lines without effect (11 folders) | 305,743 → 305,721 (−0.01%) | 14,714 |
| 2027-01-02 | unused (steps of proofs that the finished proof does not read) | 305,721 → 305,175 (−0.2%) | 14,714 |

**[AnabelianGeometry/HilbertianFields](https://github.com/dan-blank/gln-compact/commits/main/AnabelianGeometry/HilbertianFields)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-30 | clear fixes, 35 edits | 6,364 → 6,360 (−0.1%) | 430 |
| 2026-12-30 | `simp only`, 176 calls | 6,360 → 6,443 (+1.3%) | 430 |
| 2026-12-30 | unused, 1,211 declarations (AnabelianGeometry) | 6,443 → 2,735 (−57.6%) | 430 → 164 (−61.9%) |
| 2026-12-31 | unused, 2,810 declarations (AnabelianGeometry) | 2,735 → 2,613 (−4.5%) | 164 |
| 2026-12-31 | unused (declarations that nothing uses) | 2,613 → 2,604 (−0.3%) | 164 |
| 2026-12-31 | clean: 72,038 lines without effect removed | 2,604 → 2,551 (−2.0%) | 164 |
| 2027-01-02 | unused (steps of proofs that the finished proof does not read) | 2,551 → 2,549 (−0.1%) | 164 |

**[ArtinConjecture](https://github.com/dan-blank/gln-compact/commits/main/ArtinConjecture)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-31 | duplicates, 37 statements (ArtinConjecture/AllFieldsProofs) | 2,528,959 → 2,528,570 (−0.02%) | 185,133 → 185,072 (−0.03%) |
| 2026-12-31 | duplicates, 2,959 statements (ArtinConjecture/SolubleLayers) | 2,528,570 → 2,501,137 (−1.1%) | 185,072 → 182,792 (−1.2%) |
| 2026-12-31 | duplicates, 42 statements (copied sets) | 2,501,137 → 2,500,868 (−0.01%) | 182,792 → 182,774 (−0.01%) |
| 2026-12-31 | unused, 14,992 declarations | 2,500,868 → 2,367,184 (−5.3%) | 182,774 → 173,065 (−5.3%) |
| 2026-12-31 | repairs (13 files of the merge of copied sets (da72c8180)) | 2,367,184 | 173,065 |
| 2026-12-31 | unused (declarations that nothing uses) | 2,367,184 → 2,352,900 (−0.6%) | 173,065 → 171,933 (−0.7%) |
| 2026-12-31 | unused, cut at the import lines (what only the part without users needs) | 2,352,900 → 2,353,211 (+0.01%) | 171,933 |
| 2026-12-31 | unused (second names that nothing uses) | 2,353,211 → 2,353,208 (−0.0001%) | 171,933 |
| 2026-12-31 | imports: the old load order again | 2,353,208 → 2,353,326 (+0.01%) | 171,933 |
| 2026-12-31 | clean: 72,038 lines without effect removed | 2,353,326 → 2,344,573 (−0.4%) | 171,933 |
| 2026-12-31 | repairs (278 options back that an earlier clean-up took away) | 2,344,573 → 2,344,850 (+0.01%) | 171,933 |
| 2026-12-31 | clean: 42 files without a declaration removed | 2,344,850 → 2,344,711 (−0.01%) | 171,933 |
| 2026-12-31 | unused (1,448 declarations that nothing uses) | 2,344,711 → 2,343,901 (−0.03%) | 171,933 → 171,867 (−0.04%) |
| 2026-12-31 | unused (641 lines without effect) | 2,343,901 → 2,343,293 (−0.03%) | 171,867 |
| 2027-01-01 | unused (727 option lines without need) | 2,343,293 → 2,343,235 (−0.002%) | 171,867 |
| 2027-01-01 | clear fixes, an import moved, so that instances load in the old order (ArtinConjecture/SolubleLayers/ClassicalTheorems/Foundations/ClassFieldTheory) | 2,343,235 | 171,867 |
| 2027-01-01 | general, rank-two forms from the theorems for rank three and up (4 folders) | 2,343,235 → 2,343,236 (+0.00004%) | 171,867 |
| 2027-01-01 | general, soluble and Galois cases from the theorem for every number field (2 folders) | 2,343,236 → 1,786,397 (−23.8%) | 171,867 → 134,099 (−22.0%) |
| 2027-01-01 | general, the weak Satake bound from the Ramanujan clause (2 folders) | 1,786,397 → 1,786,439 (+0.002%) | 134,099 → 134,100 (+0.001%) |
| 2027-01-01 | unused, parts of theorems that no proof reads (7 folders) | 1,786,439 → 1,786,456 (+0.001%) | 134,100 |
| 2027-01-01 | unused, files that hold nothing in use (6 folders) | 1,786,456 → 1,779,534 (−0.4%) | 134,100 → 133,661 (−0.3%) |
| 2027-01-01 | general, small cases use the general theorem (7 folders) | 1,779,534 → 1,778,142 (−0.1%) | 133,661 → 133,599 (−0.05%) |
| 2027-01-01 | clear fixes, `open` lines of namespaces that are gone (6 folders) | 1,778,142 → 1,778,129 (−0.001%) | 133,599 |
| 2027-01-01 | unused, declarations that nothing needs (13 folders) | 1,778,129 → 1,754,455 (−1.3%) | 133,599 → 131,717 (−1.4%) |
| 2027-01-01 | clear fixes, command lines without effect (11 folders) | 1,754,455 → 1,754,299 (−0.01%) | 131,717 |
| 2027-01-02 | general, so this case goes (Thick: no module is shown thick as an extension) | 1,754,299 → 1,754,287 (−0.001%) | 131,717 |
| 2027-01-02 | unused (steps of proofs that the finished proof does not read) | 1,754,287 → 1,752,299 (−0.1%) | 131,717 |
| 2027-01-02 | repairs, so they no longer replace the product instance in files that do not open their namespaces (The two Borel instances on matrices over a local field are scoped) | 1,752,299 → 1,752,295 (−0.0002%) | 131,717 |
| 2027-01-02 | repairs, for any countable ring R; the four copies for number fields and the later copy for rings go. The copies for fields made every such search look for a field structure on the adeles (One instance says that `GL n R` is countable) | 1,752,295 → 1,752,294 (−0.0001%) | 131,717 |

**[ArtinConjecture/AllFieldsProofs](https://github.com/dan-blank/gln-compact/commits/main/ArtinConjecture/AllFieldsProofs)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-31 | duplicates, 37 statements | 449,907 → 449,518 (−0.1%) | 26,062 → 26,001 (−0.2%) |
| 2026-12-31 | duplicates, 2,959 statements (ArtinConjecture/SolubleLayers) | 449,518 → 449,524 (+0.001%) | 26,001 |
| 2026-12-31 | duplicates, 42 statements (copied sets) | 449,524 → 449,367 (−0.03%) | 26,001 → 25,993 (−0.03%) |
| 2026-12-31 | unused, 14,992 declarations (ArtinConjecture) | 449,367 → 429,444 (−4.4%) | 25,993 → 24,658 (−5.1%) |
| 2026-12-31 | unused (declarations that nothing uses) | 429,444 → 428,603 (−0.2%) | 24,658 → 24,633 (−0.1%) |
| 2026-12-31 | imports: the old load order again | 428,603 → 428,617 (+0.003%) | 24,633 |
| 2026-12-31 | clean: 72,038 lines without effect removed | 428,617 → 424,876 (−0.9%) | 24,633 |
| 2026-12-31 | repairs (278 options back that an earlier clean-up took away) | 424,876 → 425,153 (+0.1%) | 24,633 |
| 2026-12-31 | clean: 42 files without a declaration removed | 425,153 → 425,140 (−0.003%) | 24,633 |
| 2027-01-01 | unused (727 option lines without need) | 425,140 → 425,091 (−0.01%) | 24,633 |
| 2027-01-01 | general, soluble and Galois cases from the theorem for every number field (2 folders) | 425,091 → 425,222 (+0.03%) | 24,633 |
| 2027-01-01 | unused, files that hold nothing in use (6 folders) | 425,222 → 425,229 (+0.002%) | 24,633 |
| 2027-01-01 | general, small cases use the general theorem (7 folders) | 425,229 → 424,455 (−0.2%) | 24,633 → 24,611 (−0.1%) |
| 2027-01-01 | clear fixes, `open` lines of namespaces that are gone (6 folders) | 424,455 | 24,611 |
| 2027-01-01 | unused, declarations that nothing needs (13 folders) | 424,455 → 423,124 (−0.3%) | 24,611 → 24,570 (−0.2%) |
| 2027-01-02 | general, so this case goes (Thick: no module is shown thick as an extension) | 423,124 → 423,115 (−0.002%) | 24,570 |
| 2027-01-02 | unused (steps of proofs that the finished proof does not read) | 423,115 → 422,670 (−0.1%) | 24,570 |

**[ArtinConjecture/SolubleLayers](https://github.com/dan-blank/gln-compact/commits/main/ArtinConjecture/SolubleLayers)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-31 | duplicates, 2,959 statements | 496,581 → 469,130 (−5.5%) | 44,994 → 42,714 (−5.1%) |
| 2026-12-31 | unused, 14,992 declarations (ArtinConjecture) | 469,130 → 428,437 (−8.7%) | 42,714 → 39,270 (−8.1%) |
| 2026-12-31 | unused (declarations that nothing uses) | 428,437 → 416,968 (−2.7%) | 39,270 → 38,273 (−2.5%) |
| 2026-12-31 | unused, cut at the import lines (what only the part without users needs) | 416,968 → 417,216 (+0.1%) | 38,273 |
| 2026-12-31 | imports: the old load order again | 417,216 → 417,259 (+0.01%) | 38,273 |
| 2026-12-31 | clean: 72,038 lines without effect removed | 417,259 → 416,753 (−0.1%) | 38,273 |
| 2026-12-31 | clean: 42 files without a declaration removed | 416,753 → 416,629 (−0.03%) | 38,273 |
| 2026-12-31 | unused (1,448 declarations that nothing uses) | 416,629 → 415,962 (−0.2%) | 38,273 → 38,211 (−0.2%) |
| 2027-01-01 | unused (727 option lines without need) | 415,962 → 415,958 (−0.001%) | 38,211 |
| 2027-01-01 | clear fixes, an import moved, so that instances load in the old order (ArtinConjecture/SolubleLayers/ClassicalTheorems/Foundations/ClassFieldTheory) | 415,958 | 38,211 |
| 2027-01-01 | general, rank-two forms from the theorems for rank three and up (4 folders) | 415,958 → 415,959 (+0.0002%) | 38,211 |
| 2027-01-01 | general, soluble and Galois cases from the theorem for every number field (2 folders) | 415,959 → 235,471 (−43.4%) | 38,211 → 22,521 (−41.1%) |
| 2027-01-01 | general, the weak Satake bound from the Ramanujan clause (2 folders) | 235,471 → 235,513 (+0.02%) | 22,521 → 22,522 (+0.004%) |
| 2027-01-01 | unused, parts of theorems that no proof reads (7 folders) | 235,513 → 235,525 (+0.01%) | 22,522 |
| 2027-01-01 | unused, files that hold nothing in use (6 folders) | 235,525 → 230,804 (−2.0%) | 22,522 → 22,154 (−1.6%) |
| 2027-01-01 | clear fixes, `open` lines of namespaces that are gone (6 folders) | 230,804 → 230,801 (−0.001%) | 22,154 |
| 2027-01-01 | unused, declarations that nothing needs (13 folders) | 230,801 → 218,970 (−5.1%) | 22,154 → 21,003 (−5.2%) |
| 2027-01-01 | clear fixes, command lines without effect (11 folders) | 218,970 → 218,858 (−0.1%) | 21,003 |
| 2027-01-02 | unused (steps of proofs that the finished proof does not read) | 218,858 → 218,843 (−0.01%) | 21,003 |

**[ArtinConjecture/SolubleLayers/ClassicalTheorems/Foundations/ClassFieldTheory](https://github.com/dan-blank/gln-compact/commits/main/ArtinConjecture/SolubleLayers/ClassicalTheorems/Foundations/ClassFieldTheory)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-31 | duplicates, 2,959 statements (ArtinConjecture/SolubleLayers) | 28,289 → 805 (−97.2%) | 2,323 → 43 (−98.1%) |
| 2026-12-31 | clean: 72,038 lines without effect removed | 805 → 794 (−1.4%) | 43 |
| 2027-01-01 | clear fixes, an import moved, so that instances load in the old order | 794 | 43 |

**[AutomorphicForms](https://github.com/dan-blank/gln-compact/commits/main/AutomorphicForms)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-31 | duplicates, 42 statements (copied sets) | 598,537 → 598,170 (−0.1%) | 46,149 → 46,111 (−0.1%) |
| 2026-12-31 | unused, 932 declarations | 598,170 → 591,620 (−1.1%) | 46,111 → 45,407 (−1.5%) |
| 2026-12-31 | repairs (13 files of the merge of copied sets (da72c8180)) | 591,620 | 45,407 |
| 2026-12-31 | unused (declarations that nothing uses) | 591,620 → 579,123 (−2.1%) | 45,407 → 44,590 (−1.8%) |
| 2026-12-31 | unused, cut at the import lines (what only the part without users needs) | 579,123 → 579,109 (−0.002%) | 44,590 → 44,589 (−0.002%) |
| 2026-12-31 | imports: the old load order again | 579,109 → 579,227 (+0.02%) | 44,589 |
| 2026-12-31 | clean: 72,038 lines without effect removed | 579,227 → 579,105 (−0.02%) | 44,589 |
| 2026-12-31 | library: 13 declarations that Mathlib already has or that only served them | 579,105 → 579,093 (−0.002%) | 44,589 → 44,587 (−0.004%) |
| 2026-12-31 | clean: 42 files without a declaration removed | 579,093 → 579,080 (−0.002%) | 44,587 |
| 2026-12-31 | unused (1,448 declarations that nothing uses) | 579,080 → 579,051 (−0.01%) | 44,587 → 44,584 (−0.01%) |
| 2027-01-01 | general, rank-two forms from the theorems for rank three and up (4 folders) | 579,051 → 579,276 (+0.04%) | 44,584 → 44,604 (+0.04%) |
| 2027-01-01 | duplicates, the Ramanujan bound is proved once (2 folders) | 579,276 → 578,583 (−0.1%) | 44,604 → 44,541 (−0.1%) |
| 2027-01-01 | general, half-integral exponents from the Ramanujan clause (2 folders) | 578,583 → 541,901 (−6.3%) | 44,541 → 42,082 (−5.5%) |
| 2027-01-01 | unused, parts of theorems that no proof reads (7 folders) | 541,901 → 530,387 (−2.1%) | 42,082 → 41,362 (−1.7%) |
| 2027-01-01 | duplicates, cyclic base change is proved once (AutomorphicForms/GeneralLinear/NumberFields/Statements/Complements) | 530,387 → 530,389 (+0.0004%) | 41,362 |
| 2027-01-01 | unused, files that hold nothing in use (6 folders) | 530,389 → 530,349 (−0.01%) | 41,362 |
| 2027-01-01 | clear fixes, `open` lines of namespaces that are gone (6 folders) | 530,349 → 530,348 (−0.0002%) | 41,362 |
| 2027-01-01 | unused, declarations that nothing needs (13 folders) | 530,348 → 524,851 (−1.0%) | 41,362 → 40,653 (−1.7%) |
| 2027-01-01 | clear fixes, command lines without effect (11 folders) | 524,851 → 524,831 (−0.004%) | 40,653 |
| 2027-01-01 | repairs (cj written out at its 17 places) | 524,831 | 40,653 |
| 2027-01-02 | repairs, which it does not use; 100 files above it load about 26,500 modules less (CompletionZeros no longer imports EveryPlace.Theorem) | 524,831 → 524,830 (−0.0002%) | 40,653 |
| 2027-01-02 | repairs, since a heavier import brings a second default one (inductions over a tensor product name Mathlib's principle) | 524,830 | 40,653 |
| 2027-01-02 | unused (steps of proofs that the finished proof does not read) | 524,830 → 524,155 (−0.1%) | 40,653 |
| 2027-01-02 | repairs (Three continuity proofs are written as terms: `fun_prop` ran out of time on multiplication in `GLv`) | 524,155 | 40,653 |
| 2027-01-02 | repairs, so that norms on the infinite adeles use the instance from Mathlib again (Six files switch off the `Fintype` instances for real and complex places that newer imports bring in) | 524,155 → 524,161 (+0.001%) | 40,653 |

**[AutomorphicForms/GeneralLinear/NumberFields](https://github.com/dan-blank/gln-compact/commits/main/AutomorphicForms/GeneralLinear/NumberFields)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-31 | duplicates, 42 statements (copied sets) | 183,283 → 183,228 (−0.03%) | 15,129 → 15,125 (−0.03%) |
| 2026-12-31 | unused, 932 declarations (AutomorphicForms) | 183,228 → 178,148 (−2.8%) | 15,125 → 14,580 (−3.6%) |
| 2026-12-31 | unused (declarations that nothing uses) | 178,148 → 166,090 (−6.8%) | 14,580 → 13,784 (−5.5%) |
| 2026-12-31 | unused, cut at the import lines (what only the part without users needs) | 166,090 → 166,076 (−0.01%) | 13,784 → 13,783 (−0.01%) |
| 2026-12-31 | imports: the old load order again | 166,076 → 166,187 (+0.1%) | 13,783 |
| 2026-12-31 | clean: 72,038 lines without effect removed | 166,187 → 166,137 (−0.03%) | 13,783 |
| 2026-12-31 | library: 13 declarations that Mathlib already has or that only served them | 166,137 → 166,125 (−0.01%) | 13,783 → 13,781 (−0.01%) |
| 2026-12-31 | clean: 42 files without a declaration removed | 166,125 → 166,112 (−0.01%) | 13,781 |
| 2026-12-31 | unused (1,448 declarations that nothing uses) | 166,112 → 166,086 (−0.02%) | 13,781 → 13,779 (−0.01%) |
| 2027-01-01 | general, rank-two forms from the theorems for rank three and up (4 folders) | 166,086 → 166,311 (+0.1%) | 13,779 → 13,799 (+0.1%) |
| 2027-01-01 | general, half-integral exponents from the Ramanujan clause (2 folders) | 166,311 → 166,235 (−0.05%) | 13,799 → 13,797 (−0.01%) |
| 2027-01-01 | unused, parts of theorems that no proof reads (7 folders) | 166,235 → 154,721 (−6.9%) | 13,797 → 13,077 (−5.2%) |
| 2027-01-01 | duplicates, cyclic base change is proved once (AutomorphicForms/GeneralLinear/NumberFields/Statements/Complements) | 154,721 → 154,723 (+0.001%) | 13,077 |
| 2027-01-01 | unused, files that hold nothing in use (6 folders) | 154,723 → 154,683 (−0.03%) | 13,077 |
| 2027-01-01 | unused, declarations that nothing needs (13 folders) | 154,683 → 153,411 (−0.8%) | 13,077 → 12,966 (−0.8%) |
| 2027-01-01 | clear fixes, command lines without effect (11 folders) | 153,411 → 153,397 (−0.01%) | 12,966 |
| 2027-01-01 | repairs (cj written out at its 17 places) | 153,397 | 12,966 |
| 2027-01-02 | repairs, which it does not use; 100 files above it load about 26,500 modules less (CompletionZeros no longer imports EveryPlace.Theorem) | 153,397 → 153,396 (−0.001%) | 12,966 |
| 2027-01-02 | repairs, since a heavier import brings a second default one (inductions over a tensor product name Mathlib's principle) | 153,396 | 12,966 |
| 2027-01-02 | unused (steps of proofs that the finished proof does not read) | 153,396 → 153,301 (−0.1%) | 12,966 |
| 2027-01-02 | repairs (Three continuity proofs are written as terms: `fun_prop` ran out of time on multiplication in `GLv`) | 153,301 | 12,966 |
| 2027-01-02 | repairs, so that norms on the infinite adeles use the instance from Mathlib again (Six files switch off the `Fintype` instances for real and complex places that newer imports bring in) | 153,301 → 153,307 (+0.004%) | 12,966 |

**[AutomorphicForms/GeneralLinear/NumberFields/LFunctions](https://github.com/dan-blank/gln-compact/commits/main/AutomorphicForms/GeneralLinear/NumberFields/LFunctions)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-31 | duplicates, 42 statements (copied sets) | 41,780 → 41,725 (−0.1%) | 3,192 → 3,188 (−0.1%) |
| 2026-12-31 | unused, 932 declarations (AutomorphicForms) | 41,725 → 41,190 (−1.3%) | 3,188 → 3,140 (−1.5%) |
| 2026-12-31 | unused (declarations that nothing uses) | 41,190 → 40,889 (−0.7%) | 3,140 → 3,128 (−0.4%) |
| 2026-12-31 | unused, cut at the import lines (what only the part without users needs) | 40,889 → 40,901 (+0.03%) | 3,128 |
| 2026-12-31 | imports: the old load order again | 40,901 → 40,904 (+0.01%) | 3,128 |
| 2026-12-31 | clean: 72,038 lines without effect removed | 40,904 → 40,879 (−0.1%) | 3,128 |
| 2027-01-01 | general, rank-two forms from the theorems for rank three and up (4 folders) | 40,879 → 40,880 (+0.002%) | 3,128 |
| 2027-01-01 | unused, parts of theorems that no proof reads (7 folders) | 40,880 → 39,328 (−3.8%) | 3,128 → 3,049 (−2.5%) |
| 2027-01-01 | unused, files that hold nothing in use (6 folders) | 39,328 → 39,323 (−0.01%) | 3,049 |
| 2027-01-01 | unused, declarations that nothing needs (13 folders) | 39,323 → 39,084 (−0.6%) | 3,049 → 3,037 (−0.4%) |
| 2027-01-01 | clear fixes, command lines without effect (11 folders) | 39,084 → 39,083 (−0.003%) | 3,037 |
| 2027-01-02 | repairs, which it does not use; 100 files above it load about 26,500 modules less (CompletionZeros no longer imports EveryPlace.Theorem) | 39,083 → 39,082 (−0.003%) | 3,037 |
| 2027-01-02 | repairs, since a heavier import brings a second default one (inductions over a tensor product name Mathlib's principle) | 39,082 | 3,037 |
| 2027-01-02 | unused (steps of proofs that the finished proof does not read) | 39,082 → 39,037 (−0.1%) | 3,037 |
| 2027-01-02 | repairs (Three continuity proofs are written as terms: `fun_prop` ran out of time on multiplication in `GLv`) | 39,037 | 3,037 |
| 2027-01-02 | repairs, so that norms on the infinite adeles use the instance from Mathlib again (Six files switch off the `Fintype` instances for real and complex places that newer imports bring in) | 39,037 → 39,038 (+0.003%) | 3,037 |

**[AutomorphicForms/GeneralLinear/NumberFields/LFunctions/RiemannHypothesis](https://github.com/dan-blank/gln-compact/commits/main/AutomorphicForms/GeneralLinear/NumberFields/LFunctions/RiemannHypothesis)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-31 | unused, 932 declarations (AutomorphicForms) | 683 → 684 (+0.1%) | 58 → 55 (−5.2%) |
| 2026-12-31 | unused (declarations that nothing uses) | 684 | 55 |
| 2026-12-31 | imports: the old load order again | 684 → 687 (+0.4%) | 55 |
| 2027-01-02 | repairs, which it does not use; 100 files above it load about 26,500 modules less (CompletionZeros no longer imports EveryPlace.Theorem) | 687 → 686 (−0.1%) | 55 |

**[AutomorphicForms/GeneralLinear/NumberFields/Statements/Complements](https://github.com/dan-blank/gln-compact/commits/main/AutomorphicForms/GeneralLinear/NumberFields/Statements/Complements)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-31 | unused, 932 declarations (AutomorphicForms) | 324 → 290 (−10.5%) | 24 → 18 (−25.0%) |
| 2026-12-31 | unused (declarations that nothing uses) | 290 → 289 (−0.3%) | 18 |
| 2026-12-31 | imports: the old load order again | 289 → 290 (+0.3%) | 18 |
| 2027-01-01 | unused, parts of theorems that no proof reads (7 folders) | 290 → 289 (−0.3%) | 18 |
| 2027-01-01 | duplicates, cyclic base change is proved once | 289 → 291 (+0.7%) | 18 |

**[ForMathlib](https://github.com/dan-blank/gln-compact/commits/main/ForMathlib)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-30 | clear fixes, 295 edits (ForMathlib/Compatibility) | 88,863 | 9,424 |
| 2026-12-31 | unused, 41,682 declarations (21 folders) | 88,863 → 79,932 (−10.1%) | 9,424 → 8,444 (−10.4%) |
| 2026-12-31 | unused, 3,606 declarations | 79,932 → 52,990 (−33.7%) | 8,444 → 5,190 (−38.5%) |
| 2026-12-31 | unused (declarations that nothing uses) | 52,990 → 48,416 (−8.6%) | 5,190 → 4,824 (−7.1%) |
| 2026-12-31 | unused, cut at the import lines (what only the part without users needs) | 48,416 → 48,406 (−0.02%) | 4,824 → 4,819 (−0.1%) |
| 2026-12-31 | unused (second names that nothing uses) | 48,406 → 48,402 (−0.01%) | 4,819 |
| 2026-12-31 | imports: the old load order again | 48,402 → 48,353 (−0.1%) | 4,819 |
| 2026-12-31 | clean: 72,038 lines without effect removed | 48,353 → 48,280 (−0.2%) | 4,819 |
| 2026-12-31 | repairs (278 options back that an earlier clean-up took away) | 48,280 → 48,281 (+0.002%) | 4,819 |
| 2026-12-31 | clean: 42 files without a declaration removed | 48,281 → 48,276 (−0.01%) | 4,819 |
| 2026-12-31 | unused (1,448 declarations that nothing uses) | 48,276 → 48,239 (−0.1%) | 4,819 → 4,817 (−0.04%) |
| 2027-01-01 | unused (727 option lines without need) | 48,239 → 48,235 (−0.01%) | 4,817 |
| 2027-01-01 | unused, declarations that nothing needs (13 folders) | 48,235 → 48,029 (−0.4%) | 4,817 → 4,769 (−1.0%) |
| 2027-01-01 | clear fixes, command lines without effect (11 folders) | 48,029 → 48,011 (−0.04%) | 4,769 |
| 2027-01-02 | unused (steps of proofs that the finished proof does not read) | 48,011 → 47,997 (−0.03%) | 4,769 |

**[ForMathlib/Compatibility](https://github.com/dan-blank/gln-compact/commits/main/ForMathlib/Compatibility)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-30 | clear fixes, 295 edits | 3,461 | 1,409 |
| 2026-12-31 | unused, 3,606 declarations (ForMathlib) | 3,461 → 1,039 (−70.0%) | 1,409 → 257 (−81.8%) |
| 2026-12-31 | unused (declarations that nothing uses) | 1,039 → 1,014 (−2.4%) | 257 → 253 (−1.6%) |
| 2026-12-31 | unused, cut at the import lines (what only the part without users needs) | 1,014 → 1,004 (−1.0%) | 253 → 248 (−2.0%) |
| 2026-12-31 | clean: 72,038 lines without effect removed | 1,004 → 967 (−3.7%) | 248 |
| 2027-01-01 | unused (727 option lines without need) | 967 → 963 (−0.4%) | 248 |
| 2027-01-01 | unused, declarations that nothing needs (13 folders) | 963 → 895 (−7.1%) | 248 → 221 (−10.9%) |
| 2027-01-01 | clear fixes, command lines without effect (11 folders) | 895 → 894 (−0.1%) | 221 |

**[Functoriality](https://github.com/dan-blank/gln-compact/commits/main/Functoriality)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-31 | duplicates, 42 statements (copied sets) | 2,455,518 → 2,455,404 (−0.005%) | 173,567 → 173,558 (−0.01%) |
| 2026-12-31 | unused, 20,356 declarations | 2,455,404 → 2,232,374 (−9.1%) | 173,558 → 157,270 (−9.4%) |
| 2026-12-31 | repairs (13 files of the merge of copied sets (da72c8180)) | 2,232,374 | 157,270 |
| 2026-12-31 | unused (declarations that nothing uses) | 2,232,374 → 2,203,915 (−1.3%) | 157,270 → 155,361 (−1.2%) |
| 2026-12-31 | unused, cut at the import lines (what only the part without users needs) | 2,203,915 → 2,050,707 (−7.0%) | 155,361 → 145,640 (−6.3%) |
| 2026-12-31 | unused (second names that nothing uses) | 2,050,707 → 2,050,270 (−0.02%) | 145,640 |
| 2026-12-31 | imports: the old load order again | 2,050,270 → 2,050,350 (+0.004%) | 145,640 |
| 2026-12-31 | repairs (two files that earlier deletions broke) | 2,050,350 → 2,050,332 (−0.001%) | 145,640 |
| 2026-12-31 | clean: 72,038 lines without effect removed | 2,050,332 → 2,029,232 (−1.0%) | 145,640 |
| 2026-12-31 | clean: 42 files without a declaration removed | 2,029,232 | 145,640 |
| 2026-12-31 | unused (1,448 declarations that nothing uses) | 2,029,232 → 2,026,202 (−0.1%) | 145,640 → 145,293 (−0.2%) |
| 2027-01-01 | unused (727 option lines without need) | 2,026,202 → 2,026,135 (−0.003%) | 145,293 |
| 2027-01-01 | general, soluble and Galois cases from the theorem for every number field (2 folders) | 2,026,135 → 2,026,110 (−0.001%) | 145,293 → 145,291 (−0.001%) |
| 2027-01-01 | general, the weak Satake bound from the Ramanujan clause (2 folders) | 2,026,110 → 2,023,581 (−0.1%) | 145,291 → 145,124 (−0.1%) |
| 2027-01-01 | general, degree shifting at split primes from the unramified theorem (Functoriality/SmallRank) | 2,023,581 → 2,023,613 (+0.002%) | 145,124 |
| 2027-01-01 | general, rank-two Galois statements proved without hypotheses (Functoriality/SmallRank) | 2,023,613 → 1,990,366 (−1.6%) | 145,124 → 142,750 (−1.6%) |
| 2027-01-01 | unused, parts of theorems that no proof reads (7 folders) | 1,990,366 → 1,929,374 (−3.1%) | 142,750 → 138,933 (−2.7%) |
| 2027-01-01 | general, base change from totally real fields as a special case (Functoriality/SmallRank) | 1,929,374 → 1,927,801 (−0.1%) | 138,933 → 138,856 (−0.1%) |
| 2027-01-01 | unused, files that hold nothing in use (6 folders) | 1,927,801 → 1,923,953 (−0.2%) | 138,856 → 138,674 (−0.1%) |
| 2027-01-01 | general, small cases use the general theorem (7 folders) | 1,923,953 → 1,923,931 (−0.001%) | 138,674 |
| 2027-01-01 | clear fixes, `open` lines of namespaces that are gone (6 folders) | 1,923,931 → 1,923,929 (−0.0001%) | 138,674 |
| 2027-01-01 | unused, declarations that nothing needs (13 folders) | 1,923,929 → 1,874,259 (−2.6%) | 138,674 → 135,113 (−2.6%) |
| 2027-01-01 | clear fixes, command lines without effect (11 folders) | 1,874,259 → 1,874,062 (−0.01%) | 135,113 |
| 2027-01-01 | duplicates, the existence of Taylor-Wiles systems is proved once (Functoriality/SmallRank) | 1,874,062 → 1,870,650 (−0.2%) | 135,113 → 134,846 (−0.2%) |
| 2027-01-01 | repairs, mod, up and down of RamanujanSelberg are protected, so they clash with nothing above (tr) | 1,870,650 | 134,846 |
| 2027-01-02 | unused (steps of proofs that the finished proof does not read) | 1,870,650 → 1,868,157 (−0.1%) | 134,846 |
| 2027-01-02 | repairs, so they no longer replace the product instance in files that do not open their namespaces (The two Borel instances on matrices over a local field are scoped) | 1,868,157 → 1,868,158 (+0.0001%) | 134,846 |
| 2027-01-02 | repairs (The lift to a Taylor-Wiles prime passes the weaker residual condition that the shared statement now asks for) | 1,868,158 | 134,846 |
| 2027-01-02 | repairs, for any countable ring R; the four copies for number fields and the later copy for rings go. The copies for fields made every such search look for a field structure on the adeles (One instance says that `GL n R` is countable) | 1,868,158 → 1,868,150 (−0.0004%) | 134,846 |

**[Functoriality/SmallRank](https://github.com/dan-blank/gln-compact/commits/main/Functoriality/SmallRank)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-31 | unused, 20,356 declarations (Functoriality) | 2,293,860 → 2,092,024 (−8.8%) | 162,073 → 147,380 (−9.1%) |
| 2026-12-31 | unused (declarations that nothing uses) | 2,092,024 → 2,064,704 (−1.3%) | 147,380 → 145,558 (−1.2%) |
| 2026-12-31 | unused, cut at the import lines (what only the part without users needs) | 2,064,704 → 1,911,497 (−7.4%) | 145,558 → 135,837 (−6.7%) |
| 2026-12-31 | unused (second names that nothing uses) | 1,911,497 → 1,911,127 (−0.02%) | 135,837 |
| 2026-12-31 | imports: the old load order again | 1,911,127 → 1,911,185 (+0.003%) | 135,837 |
| 2026-12-31 | repairs (two files that earlier deletions broke) | 1,911,185 → 1,911,167 (−0.001%) | 135,837 |
| 2026-12-31 | clean: 72,038 lines without effect removed | 1,911,167 → 1,891,807 (−1.0%) | 135,837 |
| 2026-12-31 | clean: 42 files without a declaration removed | 1,891,807 | 135,837 |
| 2026-12-31 | unused (1,448 declarations that nothing uses) | 1,891,807 → 1,888,792 (−0.2%) | 135,837 → 135,491 (−0.3%) |
| 2027-01-01 | unused (727 option lines without need) | 1,888,792 → 1,888,725 (−0.004%) | 135,491 |
| 2027-01-01 | general, soluble and Galois cases from the theorem for every number field (2 folders) | 1,888,725 → 1,888,700 (−0.001%) | 135,491 → 135,489 (−0.001%) |
| 2027-01-01 | general, the weak Satake bound from the Ramanujan clause (2 folders) | 1,888,700 → 1,886,171 (−0.1%) | 135,489 → 135,322 (−0.1%) |
| 2027-01-01 | general, degree shifting at split primes from the unramified theorem | 1,886,171 → 1,886,203 (+0.002%) | 135,322 |
| 2027-01-01 | general, rank-two Galois statements proved without hypotheses | 1,886,203 → 1,852,956 (−1.8%) | 135,322 → 132,948 (−1.8%) |
| 2027-01-01 | unused, parts of theorems that no proof reads (7 folders) | 1,852,956 → 1,791,965 (−3.3%) | 132,948 → 129,131 (−2.9%) |
| 2027-01-01 | general, base change from totally real fields as a special case | 1,791,965 → 1,790,392 (−0.1%) | 129,131 → 129,054 (−0.1%) |
| 2027-01-01 | unused, files that hold nothing in use (6 folders) | 1,790,392 → 1,789,455 (−0.1%) | 129,054 → 128,946 (−0.1%) |
| 2027-01-01 | general, small cases use the general theorem (7 folders) | 1,789,455 → 1,789,433 (−0.001%) | 128,946 |
| 2027-01-01 | clear fixes, `open` lines of namespaces that are gone (6 folders) | 1,789,433 → 1,789,431 (−0.0001%) | 128,946 |
| 2027-01-01 | unused, declarations that nothing needs (13 folders) | 1,789,431 → 1,739,999 (−2.8%) | 128,946 → 125,389 (−2.8%) |
| 2027-01-01 | clear fixes, command lines without effect (11 folders) | 1,739,999 → 1,739,804 (−0.01%) | 125,389 |
| 2027-01-01 | duplicates, the existence of Taylor-Wiles systems is proved once | 1,739,804 → 1,736,392 (−0.2%) | 125,389 → 125,122 (−0.2%) |
| 2027-01-01 | repairs, mod, up and down of RamanujanSelberg are protected, so they clash with nothing above (tr) | 1,736,392 | 125,122 |
| 2027-01-02 | unused (steps of proofs that the finished proof does not read) | 1,736,392 → 1,734,061 (−0.1%) | 125,122 |
| 2027-01-02 | repairs, so they no longer replace the product instance in files that do not open their namespaces (The two Borel instances on matrices over a local field are scoped) | 1,734,061 | 125,122 |
| 2027-01-02 | repairs (The lift to a Taylor-Wiles prime passes the weaker residual condition that the shared statement now asks for) | 1,734,061 | 125,122 |
| 2027-01-02 | repairs, for any countable ring R; the four copies for number fields and the later copy for rings go. The copies for fields made every such search look for a field structure on the adeles (One instance says that `GL n R` is countable) | 1,734,061 → 1,734,053 (−0.0005%) | 125,122 |

**[Functoriality/SmallRank/GaloisRepresentations/TaylorWilesSystems](https://github.com/dan-blank/gln-compact/commits/main/Functoriality/SmallRank/GaloisRepresentations/TaylorWilesSystems)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-31 | unused, 20,356 declarations (Functoriality) | 9,348 → 9,347 (−0.01%) | 659 → 658 (−0.2%) |
| 2026-12-31 | unused (second names that nothing uses) | 9,347 → 9,262 (−0.9%) | 658 |
| 2026-12-31 | clean: 72,038 lines without effect removed | 9,262 → 9,130 (−1.4%) | 658 |
| 2026-12-31 | unused (1,448 declarations that nothing uses) | 9,130 → 9,126 (−0.04%) | 658 → 657 (−0.2%) |
| 2027-01-01 | unused, declarations that nothing needs (13 folders) | 9,126 → 7,262 (−20.4%) | 657 → 521 (−20.7%) |
| 2027-01-01 | duplicates, the existence of Taylor-Wiles systems is proved once (Functoriality/SmallRank) | 7,262 → 7,260 (−0.03%) | 521 |
| 2027-01-02 | unused (steps of proofs that the finished proof does not read) | 7,260 → 7,248 (−0.2%) | 521 |
| 2027-01-02 | repairs (The lift to a Taylor-Wiles prime passes the weaker residual condition that the shared statement now asks for) | 7,248 | 521 |

**[GaussianModel](https://github.com/dan-blank/gln-compact/commits/main/GaussianModel)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-30 | clear fixes, 43 edits | 2,914,985 → 2,914,942 (−0.001%) | 305,730 |
| 2026-12-31 | unused, 41,682 declarations (21 folders) | 2,914,942 → 2,912,960 (−0.1%) | 305,730 → 305,570 (−0.1%) |
| 2026-12-31 | unused, 13,645 declarations | 2,912,960 → 2,814,507 (−3.4%) | 305,570 → 292,862 (−4.2%) |
| 2026-12-31 | unused (declarations that nothing uses) | 2,814,507 → 2,654,105 (−5.7%) | 292,862 → 279,207 (−4.7%) |
| 2026-12-31 | unused, cut at the import lines (what only the part without users needs) | 2,654,105 → 2,103,437 (−20.7%) | 279,207 → 221,825 (−20.6%) |
| 2026-12-31 | unused (second names that nothing uses) | 2,103,437 | 221,825 |
| 2026-12-31 | imports: the old load order again | 2,103,437 → 2,103,461 (+0.001%) | 221,825 |
| 2026-12-31 | repairs (two files that earlier deletions broke) | 2,103,461 → 2,103,457 (−0.0002%) | 221,825 |
| 2026-12-31 | clean: 72,038 lines without effect removed | 2,103,457 → 2,102,251 (−0.1%) | 221,825 |
| 2026-12-31 | unused (1,448 declarations that nothing uses) | 2,102,251 → 2,099,325 (−0.1%) | 221,825 → 221,495 (−0.1%) |
| 2027-01-01 | unused (727 option lines without need) | 2,099,325 → 2,099,298 (−0.001%) | 221,495 |
| 2027-01-01 | repairs, Lean uses them without a word in the text (three instances without a name are back) | 2,099,298 → 2,099,331 (+0.002%) | 221,495 → 221,498 (+0.001%) |
| 2027-01-01 | repairs, its importer takes its imports (a file left without declarations goes) | 2,099,331 → 2,099,318 (−0.001%) | 221,498 |
| 2027-01-01 | general, rank-two forms from the theorems for rank three and up (4 folders) | 2,099,318 → 1,815,574 (−13.5%) | 221,498 → 193,599 (−12.6%) |
| 2027-01-01 | duplicates, the Ramanujan bound is proved once (2 folders) | 1,815,574 → 1,781,889 (−1.9%) | 193,599 → 189,593 (−2.1%) |
| 2027-01-01 | unused, parts of theorems that no proof reads (7 folders) | 1,781,889 → 1,781,485 (−0.02%) | 189,593 → 189,533 (−0.03%) |
| 2027-01-01 | unused, files that hold nothing in use (6 folders) | 1,781,485 → 1,771,150 (−0.6%) | 189,533 → 188,372 (−0.6%) |
| 2027-01-01 | clear fixes, `open` lines of namespaces that are gone (6 folders) | 1,771,150 → 1,771,148 (−0.0001%) | 188,372 |
| 2027-01-01 | unused, declarations that nothing needs (13 folders) | 1,771,148 → 1,737,394 (−1.9%) | 188,372 → 183,891 (−2.4%) |
| 2027-01-01 | clear fixes, command lines without effect (11 folders) | 1,737,394 → 1,736,917 (−0.03%) | 183,891 |
| 2027-01-01 | repairs (two heavy import lines nobody uses go) | 1,736,917 → 1,736,915 (−0.0001%) | 183,891 |
| 2027-01-02 | general, so these two cases go (UsesOnly: a sight is never moved by flow or act) | 1,736,915 → 1,736,906 (−0.001%) | 183,891 |
| 2027-01-02 | general, so these two cases go (IsLegLineHeight: a sight is never moved by flow or act) | 1,736,906 → 1,736,895 (−0.001%) | 183,891 |
| 2027-01-02 | general, so these two cases go (Atlas.Knows: the zero map and sums are never used) | 1,736,895 → 1,736,873 (−0.001%) | 183,891 |
| 2027-01-02 | unused (steps of proofs that the finished proof does not read) | 1,736,873 → 1,736,371 (−0.03%) | 183,891 |

**[GaussianModel/AllRanks/Values/Rank](https://github.com/dan-blank/gln-compact/commits/main/GaussianModel/AllRanks/Values/Rank)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-31 | unused, 13,645 declarations (GaussianModel) | 460 → 433 (−5.9%) | 35 → 33 (−5.7%) |
| 2026-12-31 | unused (declarations that nothing uses) | 433 → 396 (−8.5%) | 33 → 28 (−15.2%) |
| 2027-01-02 | general, so these two cases go (UsesOnly: a sight is never moved by flow or act) | 396 → 387 (−2.3%) | 28 |

**[GaussianModel/FormsAsCovers/MainTheorem](https://github.com/dan-blank/gln-compact/commits/main/GaussianModel/FormsAsCovers/MainTheorem)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-31 | unused, 13,645 declarations (GaussianModel) | 432,371 → 415,806 (−3.8%) | 34,315 → 32,784 (−4.5%) |
| 2026-12-31 | unused (declarations that nothing uses) | 415,806 → 410,400 (−1.3%) | 32,784 → 32,245 (−1.6%) |
| 2026-12-31 | imports: the old load order again | 410,400 → 410,403 (+0.001%) | 32,245 |
| 2026-12-31 | clean: 72,038 lines without effect removed | 410,403 → 409,854 (−0.1%) | 32,245 |
| 2026-12-31 | unused (1,448 declarations that nothing uses) | 409,854 → 409,768 (−0.02%) | 32,245 → 32,242 (−0.01%) |
| 2027-01-01 | repairs, its importer takes its imports (a file left without declarations goes) | 409,768 → 409,755 (−0.003%) | 32,242 |
| 2027-01-01 | duplicates, the Ramanujan bound is proved once (2 folders) | 409,755 → 409,805 (+0.01%) | 32,242 |
| 2027-01-01 | unused, files that hold nothing in use (6 folders) | 409,805 → 409,719 (−0.02%) | 32,242 → 32,237 (−0.02%) |
| 2027-01-01 | unused, declarations that nothing needs (13 folders) | 409,719 → 407,839 (−0.5%) | 32,237 → 32,027 (−0.7%) |
| 2027-01-01 | clear fixes, command lines without effect (11 folders) | 407,839 → 407,781 (−0.01%) | 32,027 |
| 2027-01-02 | unused (steps of proofs that the finished proof does not read) | 407,781 → 407,636 (−0.04%) | 32,027 |

**[GaussianModel/FormsAsCovers/Sheaf](https://github.com/dan-blank/gln-compact/commits/main/GaussianModel/FormsAsCovers/Sheaf)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-31 | unused, 13,645 declarations (GaussianModel) | 5,381 → 4,277 (−20.5%) | 458 → 369 (−19.4%) |
| 2026-12-31 | unused (declarations that nothing uses) | 4,277 → 3,152 (−26.3%) | 369 → 283 (−23.3%) |
| 2027-01-01 | repairs, Lean uses them without a word in the text (three instances without a name are back) | 3,152 → 3,185 (+1.0%) | 283 → 286 (+1.1%) |
| 2027-01-01 | unused, declarations that nothing needs (13 folders) | 3,185 → 2,224 (−30.2%) | 286 → 183 (−36.0%) |
| 2027-01-01 | clear fixes, command lines without effect (11 folders) | 2,224 → 2,209 (−0.7%) | 183 |

**[GaussianModel/FormsAsCovers/ShtukaSquare/Jets](https://github.com/dan-blank/gln-compact/commits/main/GaussianModel/FormsAsCovers/ShtukaSquare/Jets)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-31 | unused, 13,645 declarations (GaussianModel) | 701 → 671 (−4.3%) | 51 → 46 (−9.8%) |
| 2027-01-02 | general, so these two cases go (IsLegLineHeight: a sight is never moved by flow or act) | 671 → 660 (−1.6%) | 46 |

**[Motives](https://github.com/dan-blank/gln-compact/commits/main/Motives)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-31 | unused, 41,682 declarations (21 folders) | 154,375 → 153,914 (−0.3%) | 12,631 → 12,609 (−0.2%) |
| 2026-12-31 | unused, 770 declarations | 153,914 → 149,290 (−3.0%) | 12,609 → 11,921 (−5.5%) |
| 2026-12-31 | unused (declarations that nothing uses) | 149,290 → 149,218 (−0.05%) | 11,921 → 11,914 (−0.1%) |
| 2026-12-31 | unused (second names that nothing uses) | 149,218 | 11,914 |
| 2026-12-31 | imports: the old load order again | 149,218 → 149,222 (+0.003%) | 11,914 |
| 2026-12-31 | clean: 72,038 lines without effect removed | 149,222 → 148,790 (−0.3%) | 11,914 |
| 2026-12-31 | clean: 42 files without a declaration removed | 148,790 | 11,914 |
| 2026-12-31 | unused (1,448 declarations that nothing uses) | 148,790 → 148,786 (−0.003%) | 11,914 → 11,913 (−0.01%) |
| 2027-01-01 | unused (727 option lines without need) | 148,786 → 148,783 (−0.002%) | 11,913 |
| 2027-01-01 | unused, declarations that nothing needs (13 folders) | 148,783 → 148,700 (−0.1%) | 11,913 → 11,896 (−0.1%) |
| 2027-01-01 | clear fixes, command lines without effect (11 folders) | 148,700 → 148,695 (−0.003%) | 11,896 |
| 2027-01-02 | unused (steps of proofs that the finished proof does not read) | 148,695 → 148,632 (−0.04%) | 11,896 |

**[PCurvature](https://github.com/dan-blank/gln-compact/commits/main/PCurvature)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-31 | unused, 156 declarations | 60,797 → 59,927 (−1.4%) | 5,987 → 5,833 (−2.6%) |
| 2026-12-31 | unused (declarations that nothing uses) | 59,927 → 59,910 (−0.03%) | 5,833 |
| 2026-12-31 | imports: the old load order again | 59,910 → 59,913 (+0.01%) | 5,833 |
| 2026-12-31 | clean: 72,038 lines without effect removed | 59,913 → 59,905 (−0.01%) | 5,833 |
| 2027-01-01 | unused, declarations that nothing needs (13 folders) | 59,905 → 59,889 (−0.03%) | 5,833 → 5,827 (−0.1%) |
| 2027-01-02 | unused (steps of proofs that the finished proof does not read) | 59,889 → 59,879 (−0.02%) | 5,827 |

**[PadicHodgeTheory](https://github.com/dan-blank/gln-compact/commits/main/PadicHodgeTheory)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-31 | unused, 41,682 declarations (21 folders) | 31,398 → 30,858 (−1.7%) | 2,499 → 2,461 (−1.5%) |
| 2026-12-31 | unused, 72 declarations | 30,858 → 30,063 (−2.6%) | 2,461 → 2,397 (−2.6%) |
| 2026-12-31 | unused (declarations that nothing uses) | 30,063 → 30,012 (−0.2%) | 2,397 → 2,396 (−0.04%) |
| 2027-01-02 | unused (steps of proofs that the finished proof does not read) | 30,012 → 29,986 (−0.1%) | 2,396 |

**[Reciprocity](https://github.com/dan-blank/gln-compact/commits/main/Reciprocity)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-31 | unused, 5,428 declarations | 1,509,894 → 1,468,576 (−2.7%) | 109,144 → 104,525 (−4.2%) |
| 2026-12-31 | unused (declarations that nothing uses) | 1,468,576 → 1,467,452 (−0.1%) | 104,525 → 104,450 (−0.1%) |
| 2026-12-31 | unused (second names that nothing uses) | 1,467,452 → 1,467,392 (−0.004%) | 104,450 |
| 2026-12-31 | imports: the old load order again | 1,467,392 → 1,467,409 (+0.001%) | 104,450 |
| 2026-12-31 | clean: 72,038 lines without effect removed | 1,467,409 → 1,453,464 (−1.0%) | 104,450 |
| 2026-12-31 | clean: 42 files without a declaration removed | 1,453,464 → 1,453,451 (−0.001%) | 104,450 |
| 2027-01-01 | unused (727 option lines without need) | 1,453,451 → 1,453,448 (−0.0002%) | 104,450 |
| 2027-01-01 | general, good reduction over Q from the theorem for every number field (2 folders) | 1,453,448 → 1,453,505 (+0.004%) | 104,450 → 104,454 (+0.004%) |
| 2027-01-01 | general, half-integral exponents from the Ramanujan clause (2 folders) | 1,453,505 | 104,454 |
| 2027-01-01 | unused, parts of theorems that no proof reads (7 folders) | 1,453,505 | 104,454 |
| 2027-01-01 | unused, declarations that nothing needs (13 folders) | 1,453,505 → 1,453,331 (−0.01%) | 104,454 → 104,406 (−0.05%) |
| 2027-01-01 | clear fixes, command lines without effect (11 folders) | 1,453,331 → 1,453,330 (−0.0001%) | 104,406 |
| 2027-01-01 | repairs (an instance for every commutative subgroup is scoped; it made searches above run out of time) | 1,453,330 | 104,406 |
| 2027-01-02 | unused (steps of proofs that the finished proof does not read) | 1,453,330 → 1,452,170 (−0.1%) | 104,406 |
| 2027-01-02 | repairs, so they no longer replace the product instance in files that do not open their namespaces (The two Borel instances on matrices over a local field are scoped) | 1,452,170 → 1,452,175 (+0.0003%) | 104,406 |
| 2027-01-02 | repairs, so its statements on matrix integrals mean what they meant before (The file on finite extensions opens the scope of the Borel instance on matrices over a local field) | 1,452,175 → 1,452,176 (+0.0001%) | 104,406 |

**[Reciprocity/RegularWeight/GaloisCohomology/GreenbergWiles](https://github.com/dan-blank/gln-compact/commits/main/Reciprocity/RegularWeight/GaloisCohomology/GreenbergWiles)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-31 | unused, 5,428 declarations (Reciprocity) | 3,128 → 3,127 (−0.03%) | 194 → 193 (−0.5%) |
| 2026-12-31 | clean: 72,038 lines without effect removed | 3,127 → 3,116 (−0.4%) | 193 |
| 2027-01-01 | repairs (an instance for every commutative subgroup is scoped; it made searches above run out of time) | 3,116 | 193 |
| 2027-01-02 | unused (steps of proofs that the finished proof does not read) | 3,116 → 3,115 (−0.03%) | 193 |

**[Reciprocity/RegularWeight/PadicGroups/LocalLanglands](https://github.com/dan-blank/gln-compact/commits/main/Reciprocity/RegularWeight/PadicGroups/LocalLanglands)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-31 | unused, 5,428 declarations (Reciprocity) | 6,696 → 6,694 (−0.03%) | 538 → 536 (−0.4%) |
| 2026-12-31 | clean: 72,038 lines without effect removed | 6,694 → 6,679 (−0.2%) | 536 |
| 2027-01-02 | unused (steps of proofs that the finished proof does not read) | 6,679 → 6,675 (−0.1%) | 536 |
| 2027-01-02 | repairs, so its statements on matrix integrals mean what they meant before (The file on finite extensions opens the scope of the Borel instance on matrices over a local field) | 6,675 → 6,676 (+0.01%) | 536 |

**[Results](https://github.com/dan-blank/gln-compact/commits/main/Results)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-31 | duplicates, 42 statements (copied sets) | 167,509 → 167,460 (−0.03%) | 12,750 → 12,748 (−0.02%) |
| 2026-12-31 | unused, 441 declarations | 167,460 → 165,446 (−1.2%) | 12,748 → 12,597 (−1.2%) |
| 2026-12-31 | repairs (13 files of the merge of copied sets (da72c8180)) | 165,446 | 12,597 |
| 2026-12-31 | unused (declarations that nothing uses) | 165,446 → 165,178 (−0.2%) | 12,597 |
| 2026-12-31 | unused, cut at the import lines (what only the part without users needs) | 165,178 | 12,597 |
| 2026-12-31 | imports: the old load order again | 165,178 → 165,180 (+0.001%) | 12,597 |
| 2026-12-31 | clean: 72,038 lines without effect removed | 165,180 → 163,443 (−1.1%) | 12,597 |
| 2027-01-01 | general, rank-two forms from the theorems for rank three and up (4 folders) | 163,443 → 163,445 (+0.001%) | 12,597 |
| 2027-01-01 | repairs, mod, up and down of RamanujanSelberg are protected, so they clash with nothing above (tr) | 163,445 | 12,597 |
| 2027-01-02 | unused (steps of proofs that the finished proof does not read) | 163,445 → 163,423 (−0.01%) | 12,597 |
| 2027-01-02 | repairs, so they no longer replace the product instance in files that do not open their namespaces (The two Borel instances on matrices over a local field are scoped) | 163,423 | 12,597 |

**[ZilberPink](https://github.com/dan-blank/gln-compact/commits/main/ZilberPink)**

| Date | Step | Code lines | Theorems |
|:--|:--|:--|:--|
| 2026-12-30 | unused, 2,103 declarations (AbelianVarieties/IsogenyEstimate) | 158,620 → 157,828 (−0.5%) | 8,877 → 8,844 (−0.4%) |
| 2026-12-30 | unused, 3,786 declarations (AbcConjecture/NumberFields/ThetaHeights) | 157,828 → 157,856 (+0.02%) | 8,844 |
| 2026-12-30 | unused, 2,317 declarations | 157,856 → 137,609 (−12.8%) | 8,844 → 7,828 (−11.5%) |
| 2026-12-30 | unused, 368 declarations (AbelianVarieties/IsogenyEstimate) | 137,609 → 137,608 (−0.001%) | 7,828 |
| 2026-12-31 | unused, 41,682 declarations (21 folders) | 137,608 → 128,586 (−6.6%) | 7,828 → 7,534 (−3.8%) |
| 2026-12-31 | duplicates, 42 statements (copied sets) | 128,586 → 127,860 (−0.6%) | 7,534 → 7,457 (−1.0%) |
| 2026-12-31 | unused, 3,231 declarations | 127,860 → 86,563 (−32.3%) | 7,457 → 5,219 (−30.0%) |
| 2026-12-31 | repairs (13 files of the merge of copied sets (da72c8180)) | 86,563 → 86,857 (+0.3%) | 5,219 → 5,250 (+0.6%) |
| 2026-12-31 | unused (declarations that nothing uses) | 86,857 → 85,818 (−1.2%) | 5,250 → 5,229 (−0.4%) |
| 2026-12-31 | imports: the old load order again | 85,818 → 85,843 (+0.03%) | 5,229 |
| 2026-12-31 | clean: 72,038 lines without effect removed | 85,843 → 85,049 (−0.9%) | 5,229 |
| 2026-12-31 | unused (1,448 declarations that nothing uses) | 85,049 → 84,744 (−0.4%) | 5,229 → 5,184 (−0.9%) |
| 2027-01-01 | general, small cases use the general theorem (7 folders) | 84,744 → 84,724 (−0.02%) | 5,184 |
| 2027-01-01 | unused, declarations that nothing needs (13 folders) | 84,724 → 84,444 (−0.3%) | 5,184 → 5,171 (−0.3%) |
| 2027-01-02 | unused (steps of proofs that the finished proof does not read) | 84,444 → 84,321 (−0.1%) | 5,171 |

The `simp only` steps make the text longer on purpose, by 83 lines so far: a call that names its lemmas is more stable when a library changes, and shows what the step rests on.
