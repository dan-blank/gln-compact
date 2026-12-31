import Mathlib
import AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.OrdinaryFrobenius

noncomputable section

namespace PadicSections
namespace G
namespace OrdinaryConstantExtensionIff

open OrdinaryFrobeniusCriterion

theorem comap_ne_top {A B : Type} [Field A] [Field B] (φ : HE.Cl A ≃+* HE.Cl B)
    (s : ValuationSubring (HE.Cl B)) (hs : s ≠ ⊤) : s.comap φ.toRingHom ≠ ⊤ := by
  intro h
  apply hs
  ext b
  refine ⟨fun _ => ValuationSubring.mem_top _, fun _ => ?_⟩
  have : φ.symm b ∈ s.comap φ.toRingHom := by rw [h]; exact ValuationSubring.mem_top _
  have h2 : φ (φ.symm b) ∈ s := this
  rwa [RingEquiv.apply_symm_apply] at h2

end OrdinaryConstantExtensionIff
end G
end PadicSections
