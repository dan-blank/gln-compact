import Mathlib
set_option autoImplicit false
namespace ArtinGaloisProofs.f6_63v
open Matrix

variable {L L' : Type} [Field L] [Field L'] (ι : L →+* L')

structure FieldExtensionCoordinates where
  J : Type
  b : J → L'
  φ : J → L' → L
  add : ∀ j z w, φ j (z + w) = φ j z + φ j w
  smul : ∀ j c z, φ j (ι c * z) = c * φ j z
  rc : ∀ s : Finset L', ∃ S : Finset J, ∀ z ∈ s, z = ∑ j ∈ S, ι (φ j z) * b j
  one : ∃ j, φ j 1 ≠ 0

variable {ι} (C : FieldExtensionCoordinates ι)

theorem FieldExtensionCoordinates.map (j : C.J) (c : L) : C.φ j (ι c) = c * C.φ j 1 := by
  rw [← C.smul, mul_one]

variable {m n : ℕ} (M : Matrix (Fin m) (Fin n) L)

end ArtinGaloisProofs.f6_63v
