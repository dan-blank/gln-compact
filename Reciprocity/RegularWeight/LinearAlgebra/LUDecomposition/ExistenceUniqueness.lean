import Reciprocity.RegularWeight.LinearAlgebra.LUDecomposition.UnipotentFactor

noncomputable section
open Matrix ChangeOfWeight.LowerUpperIntegrality

namespace ChangeOfWeight.IwahoriLUDecomposition
variable {F : Type*} [Field F] {m : ℕ}

def LeadingMinorsNeZero (g : Matrix (Fin m) (Fin m) F) : Prop := ∀ (k : ℕ) (hk : k ≤ m), leadingPrincipalMinor g k hk ≠ 0

theorem exists_LU {g : Matrix (Fin m) (Fin m) F} (hD : LeadingMinorsNeZero g) :
    ∃ L U : Matrix (Fin m) (Fin m) F, L.IsLowerTriangular ∧ (∀ i, L i i ≠ 0) ∧ IsUni U ∧
      g = L * U := by
  have hm : ∀ V : Matrix (Fin m) (Fin m) F, IsUni V → ∀ (k : ℕ) (hk : k ≤ m),
      leadingPrincipalMinor (g * V) k hk ≠ 0 := fun V hV k hk => by
    rw [leadingPrincipalMinor_mul_up _ hV.1, leadingPrincipalMinor_uni _ hV, mul_one]; exact hD k hk
  obtain ⟨V, hV, hlow⟩ := elim_exists g fun V hV kk hr =>
    isUnit_iff_ne_zero.2 (pivot_ne_zero_of_leadingPrincipalMinor kk hr (hm V hV _ _))
  refine ⟨g * V, V⁻¹, hlow, fun i => pivot_ne_zero_of_leadingPrincipalMinor i (rowsLow_of_low hlow i) (hm V hV _ _),
    uni_inv hV, ?_⟩
  rw [Matrix.mul_assoc, uni_mul_inv hV, Matrix.mul_one]

theorem low_eq {g L U : Matrix (Fin m) (Fin m) F} (hL : L.IsLowerTriangular)
    (h0 : ∀ i, L i i ≠ 0) (hU : IsUni U) (hg : g = L * U) : low g = L := by
  rw [low, up_eq hL h0 hU hg, hg, Matrix.mul_assoc, uni_mul_inv hU, Matrix.mul_one]

theorem up_uni {g : Matrix (Fin m) (Fin m) F} (hD : LeadingMinorsNeZero g) : IsUni (up g) := by
  obtain ⟨L, U, hL, h0, hU, hg⟩ := exists_LU hD
  rw [up_eq hL h0 hU hg]; exact hU

theorem low_lower {g : Matrix (Fin m) (Fin m) F} (hD : LeadingMinorsNeZero g) :
    (low g).IsLowerTriangular := by
  obtain ⟨L, U, hL, h0, hU, hg⟩ := exists_LU hD
  rw [low_eq hL h0 hU hg]; exact hL

theorem low_diag_ne {g : Matrix (Fin m) (Fin m) F} (hD : LeadingMinorsNeZero g) (i : Fin m) :
    low g i i ≠ 0 := by
  obtain ⟨L, U, hL, h0, hU, hg⟩ := exists_LU hD
  rw [low_eq hL h0 hU hg]; exact h0 i

theorem low_mul_up {g : Matrix (Fin m) (Fin m) F} (hD : LeadingMinorsNeZero g) : low g * up g = g := by
  rw [low, Matrix.mul_assoc, uni_inv_mul (up_uni hD), Matrix.mul_one]

end ChangeOfWeight.IwahoriLUDecomposition
