import Mathlib
import AnabelianGeometry.Foundations.AbelianVarieties.ThetaTensorSpan.ChangeOfData
import AnabelianGeometry.Foundations.AbelianVarieties.KummerPairing.RationalNormalization
import AnabelianGeometry.Foundations.AbelianVarieties.CartierThetaSections.PrincipalGenerator
import AnabelianGeometry.Foundations.Curves.CartierOnProduct.PowerExpansion

noncomputable section

open Classical

open scoped TensorProduct

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace ThetaTensorSpanPart01

section S

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem valuation_eq_one_at_genericPoint {C : Cv K Ω} {L' : IntermediateField K Ω} {V : C.CurvePlace₂} (hV : C.IsGenericPointOver L' V) {f : C.F}
    (hf : f ∈ C.FunctionSubfieldOver L') (hf0 : f ≠ 0) : V.1.valuation f = 1 := by
  have key : ∀ g ∈ C.FunctionSubfieldOver L', g ≠ 0 → ¬ V.1.valuation g < 1 := by
    intro g hg hg0 hlt
    have hgV : g ∈ V.1 := (V.1.valuation_le_one_iff _).1 hlt.le
    refine hV g hg ?_ ⟨hgV, 0, zero_mem _, by rwa [map_zero, sub_zero]⟩
    rintro ⟨c, -, rfl⟩
    exact hg0 (by rw [Cv.eq_zero_of_curve_valuation_algebraMap_lt_one C V c hlt, map_zero])
  rcases lt_trichotomy (V.1.valuation f) 1 with h | h | h
  · exact absurd h (key f hf hf0)
  · exact h
  · have := key f⁻¹ (inv_mem hf) (inv_ne_zero hf0)
    rw [map_inv₀] at this
    exact absurd (inv_lt_one_of_one_lt₀ h) this

theorem not_rational_of_generic {C : Cv K Ω} {L0 L' : IntermediateField K Ω} (hle : L0 ≤ L') {V : C.CurvePlace₂}
    (hV : C.IsGenericPointOver L' V) : ¬ C.IsRationalPointOver L0 V := by
  rintro ⟨⟨t, ht, hu⟩, -⟩
  have hpos := PadicSections.G.ThetaVarieties.RiemannRochSpaceMembership₂.valuation_pos_of_isUnif₈ hu
  have ht0 : t ≠ 0 := by rintro rfl; rw [map_zero] at hpos; exact lt_irrefl _ hpos
  have h1 := valuation_eq_one_at_genericPoint hV (FL_le_of_le hle ht) ht0
  exact absurd hu.1 (by rw [h1]; exact lt_irrefl _)

end S

end ThetaTensorSpanPart01

namespace ThetaTensorSpanPart01

theorem d0 {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h)
    {C : Cv K Ω} (hC : C.IsCurveModel) {π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} {L L' : IntermediateField K Ω} (hL : IsAlgClosedFiniteTrdeg L)
    (hLL : L ≤ L') {P : C.CurvePlace₂} (hP : C.IsGenericPointOver L' P) {a : T.M} {D : C.Dv} {e : T.M → C.F}
    {c : C.CurvePlace₂ → T.M → Ωˣ} (hK : Kvc C T π a D e c) (he : ∀ b, T.IsFixedOverSubfield L b → e b ∈ C.FunctionSubfieldOver L)
    {y : T.M} (hy : π P = ZarhinThetaJacobians.cl T y) : D P = 0 := by
  obtain ⟨β, hβk, n1, n2⟩ := SpanTransferConstruction.beta hp hT y a
  obtain ⟨hne, hv, -⟩ := ExactOrderValuation.ord_exact p K k Ω hp hU C hC T π a D e c hK P y β hy n1 n2
  have hβL : T.IsFixedOverSubfield L β := fixed_of_fixed_baseField (baseField_le_of_closed hU hL) hβk
  have h1 := valuation_eq_one_at_genericPoint hP (FL_le_of_le hLL (he β hβL)) hne
  rw [h1] at hv
  have hu := isUnif_chosen_uniformizer hC.1 P
  have e1 : P.1.valuation (un C P) ^ (0 : ℤ) = P.1.valuation (un C P) ^ (-D P) := by
    rw [zpow_zero]; exact hv
  have i1 := (PadicSections.G.ThetaVarieties.RiemannRochSpaceMembership₂.valuation_zpow_le_zpow_iff_of_isUnif₃ hu).1 e1.le
  have i2 := (PadicSections.G.ThetaVarieties.RiemannRochSpaceMembership₂.valuation_zpow_le_zpow_iff_of_isUnif₃ hu).1 e1.ge
  omega

theorem val {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ} {T : ThetaVarietyData K Ω}
    (hT : T.IsThetaVariety p k h) {C : Cv K Ω} (hC : C.IsCurveModel) {π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} {L L' : IntermediateField K Ω}
    (hL : IsAlgClosedFiniteTrdeg L) (hLL : L ≤ L') {P : C.CurvePlace₂} (hP : C.IsGenericPointOver L' P) {a : T.M} {D : C.Dv} {e : T.M → C.F}
    {c : C.CurvePlace₂ → T.M → Ωˣ} (hK : Kvc C T π a D e c) (he : ∀ b, T.IsFixedOverSubfield L b → e b ∈ C.FunctionSubfieldOver L)
    {y : T.M} (hy : π P = ZarhinThetaJacobians.cl T y) {b : T.M} (hb : T.ϑ (y + b) ≠ 0) {r : C.F}
    (hr : r ∈ C.FunctionSubfieldOver (k0 K k Ω)) :
    C.cf P (un C P) 0 (r * e b) = C.vl P r * ((c P y : Ω) * (T.ϑ (y + a + b) / T.ϑ (y + b))) := by
  have hD := d0 hp hU hT hC hL hLL hP hK he hy
  obtain ⟨m1, v1⟩ := value_eq_mul_theta_ratio p K k Ω hp hU C hC T π hK hD hy hb
  have hk := (baseField_le_of_closed hU hL).trans hLL
  have hrV : r ∈ P.1 := by
    by_cases hr0 : r = 0
    · rw [hr0]; exact zero_mem _
    · exact (P.1.valuation_le_one_iff _).1 (valuation_eq_one_at_genericPoint hP (FL_le_of_le hk hr) hr0).le
  rw [coeff_zero_eq_placeValue hU hp hC (mul_mem hrV m1), value_mul_of_regular p K k Ω hp hU C hC P hrV m1, v1]

end ThetaTensorSpanPart01

end PadicSections.G.Mv
