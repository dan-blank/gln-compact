import Mathlib
import AnabelianGeometry.Foundations.Curves.DiagonalVanishingOrder.TorsionCardinality
import AnabelianGeometry.Foundations.Curves.CoordinateReduction.Main

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.ThetaVarieties.SpecializationComposition PadicSections.G.ThetaVarieties.GenericPairOverField

theorem rp_eq_of_ct {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel)
    (P₂ V : C.CurvePlace₂) (hG : C.IsGenericPointOver (k0 K k Ω) P₂) (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F)
    (rp : C.CurvePlace₂ → C.CurvePlace₂) (hR : C.IsCurveReductionAlong (k0 K k Ω) s u rd rp) (hct : PlaceSpecializesTo C (k0 K k Ω) s P₂ V) : rp P₂ = V := by
  haveI : IsAlgClosed Ω := hU.2.2.1
  have hcj : C.HasLaurentCoefficients := hasLaurentCoefficients_of_isUniversalDomain laurentExpansion_Cf_holds p K k Ω hp hU C hC
  have hun : ∀ W : C.CurvePlace₂, ∃ t, B.IsUnif W t := fun W => (PadicSections.V.CBaseT_base Ω C.F hC.1).2.1 W
  obtain ⟨-, -, -, h4, -, h6, -, h8, -⟩ := hR
  set y := rp P₂
  symm
  refine (gn_holds₃ p K k Ω hp hU C hC).2.1 V y fun f hf hfy => ?_
  have hfF : f ∈ C.FunctionSubfieldOver (k0 K k Ω) := Subfield.subset_closure (Or.inl hf)
  obtain ⟨hfu, hrd⟩ := h4 f hfF
  have ty : s.SpecializesTo₂ (C.vl P₂ f) (C.vl y f) := by
    have := (h8 ⟨f, hfu⟩ y fun x hx => (h6 x f hfF (by rw [hx]; exact hfy)).1).2 P₂ rfl
    rwa [show rd ⟨f, hfu⟩ = f from hrd] at this
  have hfV : f ∈ V.1 := by
    by_contra hfV
    have hi : f⁻¹ ∈ V.1 := (V.1.mem_or_inv_mem f).resolve_left hfV
    have hlt : V.1.valuation f⁻¹ < 1 := by
      have h1 : 1 < V.1.valuation f := by rw [← not_le, V.1.valuation_le_one_iff]; exact hfV
      rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h1
    have t0 := hct f⁻¹ (inv_mem hfF) hi
    rw [ExactOrderQuotient.placeValue_eq_zero_of_valuation_lt_one V hlt] at t0
    have hf0 : f ≠ 0 := by rintro rfl; exact hfV V.1.zero_mem
    have hv0 : C.vl P₂ f ≠ 0 := by
      intro h0; apply hf0
      refine eq_of_value_eq_at_generic_point C hcj hun _ P₂ hG hfF (zero_mem _) ?_
      rw [h0]; simpa using (value_algebraMap₂ C P₂ 0).symm
    rw [(value_inv_of_ne_zero C hcj hun P₂ (mem_place_of_genericPoint C _ P₂ hG f hfF) hv0).2] at t0
    have := to_mul s ty t0
    rw [mul_inv_cancel₀ hv0, mul_zero] at this
    exact one_ne_zero (to_unique s this (ImplicitDifferentiationAtPlace.to_one s)).symm
  exact ⟨hfV, to_unique s (hct f hfF hfV) ty⟩

end PadicSections.G
