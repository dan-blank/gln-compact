import Mathlib
import AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.EqualConstantTerms

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section G

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)

theorem eq_of_infinite_valuation_sub_lt_one (hu : ∀ V : C.CurvePlace₂, B.IsUnif V (un C V))
    (hdiv : ∀ f : C.F, f ≠ 0 → ∃ D : B.HDiv Ω C.F, B.IsDivOf Ω C.F f D)
    {S : Set C.CurvePlace₂} (hS : S.Infinite) {G G' : C.F}
    (h : ∀ V ∈ S, V.1.valuation (G' - G) < 1) : G' = G := by
  by_contra hne
  obtain ⟨D, hD⟩ := hdiv (G' - G) (sub_ne_zero.2 hne)
  apply hS
  apply (D.support.finite_toSet).subset
  intro V hV
  have hv := hD V _ (hu V)
  have h0 : 0 < V.1.valuation (un C V) := zero_lt_iff.2 (B.Voc_unif_ne_zero V (hu V))
  have hl := h V hV
  rw [hv] at hl
  have hpos : 0 < D V := by
    by_contra hle
    push Not at hle
    exact absurd hl (not_lt.2 ((one_le_zpow_iff_right_of_lt_one₀ h0 (hu V).1).2 hle))
  rw [Finset.mem_coe, Finsupp.mem_support_iff]
  omega

end G

end PadicSections.G.Mv
