import Mathlib
namespace ArtinSoluble.D.Polar
variable {G R R' : Type} [Group G] [CommRing R] [CommRing R'] {H : Subgroup G} {σ : G} {ζ ζ' : R}

structure Eig (H : Subgroup G) (σ : G) (ζ : R) (F : G → R) : Prop where
  mul : ∀ a ∈ H, ∀ b ∈ H, F (a * b) = F a + F b - F 1
  conj : ∀ a ∈ H, F (σ * a * σ⁻¹) = F 1 + ζ * (F a - F 1)

theorem Eig.map {F : G → R} (h : Eig H σ ζ F) (f : R →+* R') : Eig H σ (f ζ) fun g => f (F g) :=
  ⟨fun a ha b hb => by simp [h.mul a ha b hb], fun a ha => by simp [h.conj a ha]⟩

theorem Eig.inv {F : G → R} (h : Eig H σ ζ F) {a : G} (ha : a ∈ H) : F a⁻¹ = 2 * F 1 - F a := by
  have := h.mul a ha a⁻¹ (H.inv_mem ha)
  rw [mul_inv_cancel] at this
  linear_combination -this

variable {κ : Type} [Field κ] {z : κ}

def Poly (H : Subgroup G) (σ : G) (z : κ) : Subalgebra κ (G → κ) :=
  Algebra.adjoin κ {F | Eig H σ z F ∨ Eig H σ z⁻¹ F}

theorem Eig.line [hH : H.Normal] {F : G → κ} (h : Eig H σ z F) (hz : z ≠ 0) {a b : G} (ha : a ∈ H) (hb : b ∈ H) :
    F (a * ((σ * (a⁻¹ * b) * σ⁻¹) * (σ⁻¹ * (a⁻¹ * b) * σ))) = F a + (z + z⁻¹) * (F b - F a) := by
  have hc := H.mul_mem (H.inv_mem ha) hb
  have h1 := hH.conj_mem _ hc σ
  have h2 := hH.conj_mem' _ hc σ
  have e := h.conj _ h2
  rw [show σ * (σ⁻¹ * (a⁻¹ * b) * σ) * σ⁻¹ = a⁻¹ * b by group] at e
  rw [h.mul _ ha _ (H.mul_mem h1 h2), h.mul _ h1 _ h2, h.conj _ hc]
  rw [h.mul _ (H.inv_mem ha) _ hb, h.inv ha] at e ⊢
  field_simp
  linear_combination -e

end ArtinSoluble.D.Polar
