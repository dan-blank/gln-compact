import Mathlib
import AnabelianGeometry.Foundations.Curves.PlacesAndDivisors.SameDivisor
import AnabelianGeometry.Foundations.Curves.ConverseTheorem.ZerosAndPoles
import AnabelianGeometry.Foundations.Curves.ResidueTheorem.LogarithmicDerivativePower

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section
variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω]

theorem residue_mul_form_eq_zero (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C)
    (D : C.Dv) (V : C.CurvePlace₂) (a h : C.F)
    (ha : V.1.valuation a ≤ V.1.valuation (un C V) ^ (-D V)) (hh : h ∈ Δ.FormsWithBoundedPoles (-D)) :
    Δ.rs V (a * h) = 0 := by
  have ht := isUnif_chosen_uniformizer hC.1 V
  have hvt := B.Voc_unif_ne_zero V ht
  apply residue_eq_zero_of_regular hp hU hC Δ V
  have hL := (PadicSections.G.FunctionsWithSameDivisor.mem_riemannRochSpace_iff₃.1 hh) V (un C V) ht
  rw [map_div₀, map_mul, Δ.hK V _ ht, div_eq_mul_inv, ← zpow_neg, neg_neg]
  have e1 : V.1.valuation a * V.1.valuation h ≤
      V.1.valuation (un C V) ^ (-D V) * V.1.valuation (un C V) ^ (-(Δ.K₀ V + (-D) V)) :=
    mul_le_mul' ha hL
  have e2 := mul_le_mul_left e1 (V.1.valuation (un C V) ^ Δ.K₀ V)
  refine e2.trans (le_of_eq ?_)
  rw [← zpow_add₀ hvt, ← zpow_add₀ hvt, Finsupp.neg_apply]
  have : -D V + -(Δ.K₀ V + -D V) + Δ.K₀ V = 0 := by ring
  rw [this, zpow_zero]

end

end PadicSections.G.Mv
