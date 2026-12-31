import Mathlib

namespace LiftingRingComputation

open Matrix AlgebraicGeometry TensorProduct IsLocalRing

universe u

section Defs
variable {G : Type u} [Group G] {m : ℕ}

def Upper {A : Type u} [CommRing A] (M : Matrix (Fin m) (Fin m) A) : Prop :=
  ∀ i j, j < i → M i j = 0

def SameFlag {A : Type u} [CommRing A] (g g' : GL (Fin m) A) : Prop := Upper (g⁻¹ * g').val

def IsPt {O : Type u} [CommRing O] (ε : G →* Oˣ) {A : Type u} [CommRing A] [Algebra O A]
    (g : GL (Fin m) A) (ρ : G →* GL (Fin m) A) : Prop :=
  ∀ s, Upper (g⁻¹ * ρ s * g).val ∧
    ∀ i, (g⁻¹ * ρ s * g).val i i = algebraMap O A (((ε s)⁻¹ ^ i.val : Oˣ) : O)

def push {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) (ρ : G →* GL (Fin m) A) :
    G →* GL (Fin m) B := (GeneralLinearGroup.map φ).comp ρ

variable [TopologicalSpace G] {E : Type u} [Field E] [TopologicalSpace E]

def HZeroVanishes (χ : G →* Eˣ) : Prop := ∀ a : E, (∀ s, (χ s : E) * a = a) → a = 0

def HTwoVanishes (χ : G →* Eˣ) : Prop :=
  ∀ c : G → G → E, (Continuous fun p : G × G => c p.1 p.2) →
    (∀ s t w, (χ s : E) * c t w - c (s * t) w + c s (t * w) - c s t = 0) →
    ∃ b : G → E, Continuous b ∧ ∀ s t, c s t = (χ s : E) * b t - b (s * t) + b s

def Tate (ε : G →* Eˣ) : Prop :=
  (Continuous fun s => (ε s : E)) ∧ ¬ IsOfFinOrder ε ∧
    ∀ j : ℕ, HZeroVanishes (ε ^ (1 - (j : ℤ))) → HTwoVanishes (ε ^ j)

def IsArtinLocalAlgebra (E A : Type u) [Field E] [CommRing A] [Algebra E A] : Prop :=
  Module.Finite E A ∧ IsLocalRing A ∧ Nonempty (A →ₐ[E] E)

end Defs

end LiftingRingComputation
