import Mathlib
import AnabelianGeometry.Foundations.Valuations.FiniteFibres.Statements

noncomputable section

namespace PadicSections
namespace G

theorem inertAt_comap_symm_of_compatible {A B : Type} [Field A] [Field B] (φ : HE.Cl A ≃+* HE.Cl B)
    (σ : HE.GK A) (τ : HE.GK B) (hστ : ∀ x, φ (σ x) = τ (φ x))
    (w : ValuationSubring (HE.Cl A)) (hσ : HE.InertAt σ w) :
    HE.InertAt τ (w.comap φ.symm.toRingHom) := by
  have hinv : ∀ a, φ.symm (τ a) = σ (φ.symm a) := by
    intro a
    apply φ.injective
    rw [RingEquiv.apply_symm_apply, hστ, RingEquiv.apply_symm_apply]
  refine ⟨fun a => ?_, fun a ha => ?_⟩
  · show φ.symm (τ a) ∈ w ↔ φ.symm a ∈ w
    rw [hinv]; exact hσ.1 _
  · have ha' : φ.symm a ∈ w := ha
    have h1 := hσ.2 _ ha'
    rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at h1 ⊢
    rcases h1 with h1 | h1
    · left
      apply φ.symm.injective
      rw [map_sub, hinv, map_zero]; exact h1
    · right
      intro hmem
      apply h1
      have : φ.symm ((τ a - a)⁻¹) = (σ (φ.symm a) - φ.symm a)⁻¹ := by rw [map_inv₀, map_sub, hinv]
      rw [← this]; exact hmem

theorem comap_symm_ne_top {A B : Type} [Field A] [Field B] (φ : HE.Cl A ≃+* HE.Cl B)
    (w : ValuationSubring (HE.Cl A)) (hw : w ≠ ⊤) : w.comap φ.symm.toRingHom ≠ ⊤ := by
  intro h
  apply hw
  ext b
  refine ⟨fun _ => ValuationSubring.mem_top _, fun _ => ?_⟩
  have : φ b ∈ w.comap φ.symm.toRingHom := by rw [h]; exact ValuationSubring.mem_top _
  have h2 : φ.symm (φ b) ∈ w := this
  rwa [RingEquiv.symm_apply_apply] at h2

end G
end PadicSections
