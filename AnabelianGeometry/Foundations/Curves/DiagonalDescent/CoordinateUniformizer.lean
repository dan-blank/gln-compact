import Mathlib
import AnabelianGeometry.Foundations.Curves.DiagonalVanishingOrder.GenericValuesInjective
import AnabelianGeometry.Foundations.Curves.GenericValues.Main
import AnabelianGeometry.Foundations.Curves.CartierOperator.DerivativePoleOrder
import AnabelianGeometry.Foundations.Curves.CartierOperator.AlgebraicProperties
import AnabelianGeometry.Foundations.Curves.ResidueTheorem.UniformizerDerivative
import AnabelianGeometry.Foundations.Curves.RationalModel.Main

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem valuation_eq_one_at_genericPoint₂ {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (L : IntermediateField K Ω) (P : C.CurvePlace₂) (hP : C.IsGenericPointOver L P) (f : C.F) (hf : f ∈ C.FunctionSubfieldOver L) (hf0 : f ≠ 0) :
    P.1.valuation f = 1 := by
  have hle : P.1.valuation f ≤ 1 := (P.1.valuation_le_one_iff _).2 (PadicSections.G.mem_place_of_genericPoint C L P hP f hf)
  refine le_antisymm hle (not_lt.1 fun hlt => ?_)
  by_cases hc : f ∈ algebraMap Ω C.F '' (L : Set Ω)
  · obtain ⟨a, -, rfl⟩ := hc
    have := PadicSections.G.eq_zero_of_valuation_algebraMap_lt_one₃ C P hlt
    subst this
    exact hf0 (map_zero _)
  · exact hP f hf hc ⟨PadicSections.G.mem_place_of_genericPoint C L P hP f hf, 0, zero_mem _, by simpa using hlt⟩

theorem exists_uniformizer_deriv_unit_at_genericPoint {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hDe2 : DerivationStatementTwo) (C : Cv K Ω)
    (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) (P : C.CurvePlace₂) (hP : C.IsGenericPointOver (k0 K k Ω) P) :
    ∃ τ : C.F, B.IsUnif P τ ∧ P.1.valuation (Δ.dr τ) = 1 ∧ Δ.K₀ P = 0 := by
  obtain ⟨t, htF, -, hτ⟩ := (gn_holds₃ p K k Ω hp hU C hC).1 P
  have hdr : Δ.dr (t - algebraMap Ω C.F (C.vl P t)) = Δ.dr t := by
    rw [map_sub, Derivation.map_algebraMap, sub_zero]
  have hFt : t ∈ C.FunctionSubfieldOver (k0 K k Ω) := Subfield.subset_closure (Or.inl htF)
  have hdrF : Δ.dr t ∈ C.FunctionSubfieldOver (k0 K k Ω) := ((hDe2 p K k Ω hp hU C hC Δ).2.2.2 (k0 K k Ω)).2 t hFt
  have hne : Δ.dr t ≠ 0 := hdr ▸ derivation_uniformizer_ne_zero₂ Δ hτ
  have h1 := valuation_eq_one_at_genericPoint₂ C _ P hP _ hdrF hne
  have hK := Δ.hK P _ hτ
  rw [hdr, h1] at hK
  have g0 := valuation_unif_pos hτ
  have hinj := (zpow_right_strictAnti₀ g0 hτ.1).injective
  have h2 : -(Δ.K₀ P) = 0 := hinj (by simp only [zpow_zero]; exact hK.symm)
  exact ⟨_, hτ, by rw [hdr, h1], by omega⟩

end PadicSections.G.Mv
