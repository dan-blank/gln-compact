import ForMathlib.LFunction.Artin.Basic
later_mathlib

open Complex Finset LSeries Module
open scoped BigOperators

namespace NumberField

theorem artinLSeries_inducedClassFun_fixingSubgroup {E N : Type*} [Field E] [NumberField E]
    [Field N] [NumberField N] [Algebra ℚ N] [IsGalois ℚ N] (φ : E →+* N) {s : ℂ} (hs : 1 < s.re) :
    artinLSeries N
    ((fixingSubgroup Gal(N/ℚ) (Set.range φ)).inducedClassFun 1) s = dedekindZeta E s := by
  algebraize [φ]
  set H := fixingSubgroup Gal(N/ℚ) (Set.range φ)
  have : Fintype H := .ofFinite _
  have : IsGaloisGroup H E N := IsGaloisGroup.of_isScalarTower Gal(N/ℚ) ℚ N E
  calc artinLSeries N (H.inducedClassFun 1) s = artinLSeries N (1 : H → ℂ) s := by
        simp only [artinLSeries, artinVonMangoldt_inducedClassFun]
    _ = dedekindZeta E s := artinLSeries_one E N hs

section Gamma

open InfinitePlace MulAction MulSemiringAction

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  {G : Type*} [Group G] [MulSemiringAction G L]

noncomputable instance (priority := low) instMulActionInfinitePlace : MulAction G (InfinitePlace L) :=
  .compHom _ (toAlgAut G ℚ L)

variable [Fintype G]

variable {K L}

variable [FaithfulSMul G L]

end Gamma

end NumberField
