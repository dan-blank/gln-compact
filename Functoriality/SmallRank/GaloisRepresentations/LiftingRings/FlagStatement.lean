import Mathlib

namespace LiftingRingComputation

open Matrix AlgebraicGeometry TensorProduct IsLocalRing

universe u

section Defs
variable {G : Type u} [Group G] {m : ℕ}

def Upper {A : Type u} [CommRing A] (M : Matrix (Fin m) (Fin m) A) : Prop :=
  ∀ i j, j < i → M i j = 0

def SameFlag {A : Type u} [CommRing A] (g g' : GL (Fin m) A) : Prop := Upper (g⁻¹ * g').val

variable [TopologicalSpace G] {E : Type u} [Field E] [TopologicalSpace E]

def IsArtinLocalAlgebra (E A : Type u) [Field E] [CommRing A] [Algebra E A] : Prop :=
  Module.Finite E A ∧ IsLocalRing A ∧ Nonempty (A →ₐ[E] E)

end Defs

end LiftingRingComputation
