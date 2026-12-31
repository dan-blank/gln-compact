import Mathlib
import AnabelianGeometry.Foundations.AbelianVarieties.ThetaDivisorExistence.ThetaRatioRational
import AnabelianGeometry.Foundations.AbelianVarieties.ThetaDivisorExistence.ThetaRatioUniqueness
import AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.AdditivityInPointMain

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem value_mul_of_regular (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) (V : C.CurvePlace₂) {f g : C.F} (hf : f ∈ V.1) (hg : g ∈ V.1) :
    C.vl V (f * g) = C.vl V f * C.vl V g := by
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  have hu := isUnif_chosenUniformizer C hC.1 V
  have hcf := laurentExpansion_Cf_holds p K k Ω hp hU C hC V (un C V) hu
  have le1 : ∀ g ∈ V.1, V.1.valuation g ≤ V.1.valuation (un C V) ^ (-(0 : ℤ)) := by
    intro g hg; rw [neg_zero, zpow_zero]; exact (V.1.valuation_le_one_iff _).2 hg
  have hm := LeadingCoefficientMul₂.mul_lead C hu hcf.1 hcf.2.1 hcf.2.2.1 (le1 _ hf) (le1 _ hg)
  rw [add_zero] at hm
  rw [hcf.2.2.2 _ (V.1.mul_mem _ _ hf hg), hm, ← hcf.2.2.2 _ hf, ← hcf.2.2.2 _ hg]

theorem value_eq_mul_theta_ratio (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) (T : ThetaVarietyData K Ω) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) {a : T.M} {D : C.Dv}
    {e : T.M → C.F} {c : C.CurvePlace₂ → T.M → Ωˣ} (he : Kvc C T π a D e c) {V : C.CurvePlace₂} (hD : D V = 0)
    {y b : T.M} (hV : π V = ZarhinThetaJacobians.cl T y) (hb : T.ϑ (y + b) ≠ 0) :
    e b ∈ V.1 ∧ C.vl V (e b) = (c V y : Ω) * (T.ϑ (y + a + b) / T.ϑ (y + b)) := by
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  have hu := isUnif_chosenUniformizer C hC.1 V
  have hcf := laurentExpansion_Cf_holds p K k Ω hp hU C hC V (un C V) hu
  obtain ⟨h1, h2⟩ := he V y b (un C V) hV rfl hb
  rw [hD, neg_zero, zpow_zero] at h1
  have hm : e b ∈ V.1 := (V.1.valuation_le_one_iff _).1 h1
  refine ⟨hm, ?_⟩
  rw [hcf.2.2.2 _ hm, ← h2, hD]

theorem eq_of_values_eq_on_infinite (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) {S : Set C.CurvePlace₂} (hS : S.Infinite) {f g : C.F}
    (h : ∀ V ∈ S, f ∈ V.1 ∧ g ∈ V.1 ∧ C.vl V f = C.vl V g) : f = g := by
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  have hF : B.IsFunField Ω C.F := hC.1
  have hdiv := (PadicSections.V.CBaseT_base Ω C.F hF).2.2.1
  have hu : ∀ V : C.CurvePlace₂, B.IsUnif V (un C V) := isUnif_chosenUniformizer C hF
  have hcf := fun V : C.CurvePlace₂ => laurentExpansion_Cf_holds p K k Ω hp hU C hC V (un C V) (hu V)
  apply eq_of_infinite_valuation_sub_lt_one C hu hdiv hS
  intro V hV
  obtain ⟨m1, m2, v⟩ := h V hV
  refine valuation_sub_lt_one_of_constCoeff_eq C (hu V) (hcf V).2.1 (hcf V).2.2.1
    ((V.1.valuation_le_one_iff _).2 m2) ((V.1.valuation_le_one_iff _).2 m1) ?_
  rw [← (hcf V).2.2.2 _ m1, ← (hcf V).2.2.2 _ m2, v]

theorem fixed_of_fixed_baseField {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] {T : ThetaVarietyData K Ω} {L : IntermediateField K Ω}
    (hk : k0 K k Ω ≤ L) {X : T.M} (hX : T.IsFixedOverSubfield (k0 K k Ω) X) : T.IsFixedOverSubfield L X :=
  fun σ hσ => hX σ (fun c hc => hσ c (hk hc))

end PadicSections.G.Mv
