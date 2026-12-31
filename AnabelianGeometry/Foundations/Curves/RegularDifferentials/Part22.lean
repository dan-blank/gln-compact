import Mathlib
import AnabelianGeometry.Foundations.Curves.RegularDifferentials.Injectivity
import AnabelianGeometry.Foundations.AbelianVarieties.LogarithmicDifferentialPTorsion.ValuesLinear
import AnabelianGeometry.Foundations.Curves.CartierOperator.Formula
import AnabelianGeometry.Foundations.Curves.ResidueTheorem.ResidueKernel
import AnabelianGeometry.Foundations.Curves.ResidueTheorem.LogarithmicDerivativePower
import AnabelianGeometry.Foundations.Curves.ResidueTheorem.ResidueNondegenerate
import AnabelianGeometry.Foundations.Curves.CartierOperator.Main
import AnabelianGeometry.Foundations.Curves.DerivationProperties.Main
import AnabelianGeometry.Foundations.Curves.DiagonalDescent.CoordinateUniformizer
import AnabelianGeometry.Foundations.Curves.CoordinateReduction.Main

noncomputable section

open Classical

namespace PadicSections.G.Mv.RegularDifferentialsPart22

open PadicSections.G.ThetaVarieties PadicSections.B

section
variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] {C : Cv K Ω}

theorem regularDifferentials_lemma2 (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) {V : C.CurvePlace₂} {a : C.F}
    (ha : a ∈ V.1) {α : C.F} (hα : α ∈ Δ.FormsWithBoundedPoles 0) : Δ.rs V (a * α) = 0 := by
  apply PadicSections.G.Mv.residue_mul_form_eq_zero hp hU hC Δ 0 V a α
  · rw [Finsupp.zero_apply, neg_zero, zpow_zero]
    exact (ValuationSubring.valuation_le_one_iff _ _).2 ha
  · rwa [neg_zero]

end

end PadicSections.G.Mv.RegularDifferentialsPart22
