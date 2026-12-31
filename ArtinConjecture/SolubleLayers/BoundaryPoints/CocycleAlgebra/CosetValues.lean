import Mathlib
namespace ArtinSoluble.D.Polar
variable {G R R' : Type} [Group G] [CommRing R] [CommRing R'] {H : Subgroup G} {σ : G} {ζ ζ' : R}

structure Eig (H : Subgroup G) (σ : G) (ζ : R) (F : G → R) : Prop where
  mul : ∀ a ∈ H, ∀ b ∈ H, F (a * b) = F a + F b - F 1
  conj : ∀ a ∈ H, F (σ * a * σ⁻¹) = F 1 + ζ * (F a - F 1)

theorem Eig.map {F : G → R} (h : Eig H σ ζ F) (f : R →+* R') : Eig H σ (f ζ) fun g => f (F g) :=
  ⟨fun a ha b hb => by simp [h.mul a ha b hb], fun a ha => by simp [h.conj a ha]⟩

variable {κ : Type} [Field κ] {z : κ}

def Poly (H : Subgroup G) (σ : G) (z : κ) : Subalgebra κ (G → κ) :=
  Algebra.adjoin κ {F | Eig H σ z F ∨ Eig H σ z⁻¹ F}

end ArtinSoluble.D.Polar
