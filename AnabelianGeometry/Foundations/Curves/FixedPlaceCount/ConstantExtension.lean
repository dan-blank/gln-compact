import Mathlib
import AnabelianGeometry.Foundations.LFunctions.GeometricTower.Defs
import AnabelianGeometry.Foundations.LFunctions.Poles.Pole

noncomputable section

namespace PadicSections
namespace G
namespace GeometricFixesConstants

open B CurveTraceFormula GeometricTowerFields

variable {p : ℕ} {K : Type} [Field K]

theorem geometric_apply_constant (σ : HE.GK K) (hσ : σ ∈ HE.barPart p ⊤) (c : kk p K) : σ (c : HE.Cl K) = c := by
  have h : kk p K ≤ RingHom.eqLocusField (σ : HE.Cl K →+* HE.Cl K) (RingHom.id _) := by
    refine (Subfield.closure_le).2 fun x hx => ?_
    exact hσ.2 x hx
  exact h c.2

theorem constantExtension_le_of_algebraMap_coe (L' : IntermediateField K (HE.Cl K)) [Algebra (kk p K) L']
    (h : ∀ c : kk p K, ((algebraMap (kk p K) L' c : L') : HE.Cl K) = c) : LL p K ≤ L' := by
  refine IntermediateField.adjoin_le_iff.2 fun x hx => ?_
  have := h ⟨x, hx⟩
  have h2 := (algebraMap (kk p K) L' ⟨x, hx⟩).2
  rw [this] at h2; exact h2

end GeometricFixesConstants
end G
end PadicSections
