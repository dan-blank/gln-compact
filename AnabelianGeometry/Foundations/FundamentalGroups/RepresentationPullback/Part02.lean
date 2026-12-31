import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.RepresentationPullback.Reduction
import AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.Main
import AnabelianGeometry.Foundations.Curves.UnramifiedExtensions.ResidueFields
import AnabelianGeometry.Foundations.Curves.ChebotarevTwist.FiniteConstants
import AnabelianGeometry.Foundations.Valuations.FiniteFibres.FrobeniusExistenceStatement

noncomputable section

namespace PadicSections
namespace G

theorem mem_iff_and_valuation_sub_pow_lt_one_of_comap {A B : Type} [Field A] [Field B] (φ : HE.Cl A ≃+* HE.Cl B)
    (σ : HE.GK A) (τ : HE.GK B) (hστ : ∀ x, φ (σ x) = τ (φ x)) (s : ValuationSubring (HE.Cl B))
    (N : ℕ) (hk : ∀ a, σ a ∈ s.comap φ.toRingHom ↔ a ∈ s.comap φ.toRingHom)
    (hv : ∀ a ∈ s.comap φ.toRingHom, (s.comap φ.toRingHom).valuation (σ a - a ^ N) < 1) :
    (∀ c, τ c ∈ s ↔ c ∈ s) ∧ ∀ c ∈ s, s.valuation (τ c - c ^ N) < 1 := by
  have hc : ∀ c, τ c = φ (σ (φ.symm c)) := fun c => by rw [hστ, RingEquiv.apply_symm_apply]
  have hm : ∀ a, a ∈ s.comap φ.toRingHom ↔ φ a ∈ s := fun a => Iff.rfl
  refine ⟨fun c => ?_, fun c hcs => ?_⟩
  · rw [hc, ← hm, hk, hm, RingEquiv.apply_symm_apply]
  · have ha : φ.symm c ∈ s.comap φ.toRingHom := by rw [hm, RingEquiv.apply_symm_apply]; exact hcs
    have h1 := (comap_valuation_lt_one_iff₁₂ φ.toRingHom s _).1 (hv _ ha)
    have e : φ.toRingHom (σ (φ.symm c) - (φ.symm c) ^ N) = τ c - c ^ N := by
      rw [map_sub, map_pow]
      show φ (σ (φ.symm c)) - (φ (φ.symm c)) ^ N = _
      rw [RingEquiv.apply_symm_apply, hc]
    rw [e] at h1; exact h1

end G
end PadicSections

end
