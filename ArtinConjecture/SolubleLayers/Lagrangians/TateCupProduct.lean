import ArtinConjecture.SolubleLayers.Lagrangians.ExteriorAlgebra
set_option linter.unusedSectionVars false
namespace ArtinSoluble.T.Cup
open Finset

variable {ι G M : Type} [CommGroup G] [AddCommGroup M] (n : ℕ) (t : ι → G)
def cup : List ι → (G → M) → M
  | a :: b :: l, f => ∑ j ∈ range n, ∑ i ∈ range j, cup l fun g => f (t a ^ i * t b ^ j * g)
  | _, f => f 1
variable [LinearOrder ι]
variable {n t} {Q J K : Finset ι} {f : G → M}
variable {R : Type} [CommRing R]
def stab {X : Type} (f : G → X) : Subgroup G where
  carrier := {h | ∀ g, f (g * h) = f g}
  one_mem' := by simp
  mul_mem' a b g := by rw [← mul_assoc, b, a]
  inv_mem' a g := by rw [← a]; simp
end ArtinSoluble.T.Cup
