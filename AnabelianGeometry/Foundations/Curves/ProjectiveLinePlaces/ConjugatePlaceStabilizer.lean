import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic

noncomputable section

namespace PadicSections
namespace G
namespace ConjugatePlaceStabilizer

open B
open Pointwise

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

def placeComap (ρ : towerGaloisGroup₂ k L A l S) (W : towerPlace k L A l S) : towerPlace k L A l S :=
  ⟨W.1.comap (ρ : twT k L A l S →+* twT k L A l S), fun h => W.2.1 (by
    ext x
    constructor
    · intro _; trivial
    · intro _
      have : ρ.symm x ∈ W.1.comap (ρ : twT k L A l S →+* twT k L A l S) := by rw [h]; trivial
      simpa using this), fun c => by
    show ρ _ ∈ W.1
    rw [AlgEquiv.commutes]; exact W.2.2 c⟩

theorem placeComap_mem (ρ : towerGaloisGroup₂ k L A l S) (W : towerPlace k L A l S) (x : twT k L A l S) :
    x ∈ (placeComap ρ W).1 ↔ ρ x ∈ W.1 := Iff.rfl

theorem stab_conj (ρ : towerGaloisGroup₂ k L A l S) (W : towerPlace k L A l S) {τ : towerGaloisGroup₂ k L A l S}
    (hτ : τ ∈ twStab W) : ρ⁻¹ * τ * ρ ∈ twStab (placeComap ρ W) := by
  intro x
  rw [placeComap_mem, placeComap_mem]
  have e : ρ ((ρ⁻¹ * τ * ρ) x) = τ (ρ x) := by
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]
  rw [e]
  exact hτ (ρ x)

end ConjugatePlaceStabilizer
end G
end PadicSections
