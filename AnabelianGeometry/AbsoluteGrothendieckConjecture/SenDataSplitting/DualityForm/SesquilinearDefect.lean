import AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.Statement

namespace AbsoluteGrothendieck.W71.Du
open Matrix
noncomputable section

variable {S : Type} [CommRing S] {g n R : ℕ}

section
variable (E : S → S) (hEa : ∀ a b, E (a + b) = E a + E b) (hEm : ∀ a b, E (a * b) = E a * b + a * E b)
include hEa

def derivationAddHom₂ : S →+ S where
  toFun := E
  map_zero' := by have := hEa 0 0; rw [add_zero] at this; exact left_eq_add.mp this
  map_add' := hEa

theorem derivation_finset_sum {ι' : Type} (s : Finset ι') (f : ι' → S) : E (∑ i ∈ s, f i) = ∑ i ∈ s, E (f i) :=
  map_sum (derivationAddHom₂ E hEa) f s

include hEm
theorem derivation_dotProduct {m : Type} [Fintype m] (x y : m → S) : E (x ⬝ᵥ y) = (E ∘ x) ⬝ᵥ y + x ⬝ᵥ (E ∘ y) := by
  unfold dotProduct
  rw [derivation_finset_sum E hEa, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => hEm _ _

theorem E_mulVec {m : Type} [Fintype m] (B : Matrix m m S) (y : m → S) :
    E ∘ (B *ᵥ y) = B.map E *ᵥ y + B *ᵥ (E ∘ y) := by
  funext i
  simp only [Function.comp_apply, Pi.add_apply, mulVec]
  rw [derivation_dotProduct E hEa hEm]
  rfl
end

end
end AbsoluteGrothendieck.W71.Du
