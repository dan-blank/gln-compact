import AnabelianGeometry.Foundations.FieldTheory.GaussJacobiSums.PolynomialCharacter

noncomputable section

namespace PadicSections
namespace G
namespace HasseDavenportLift

open Polynomial Finset

variable {F R : Type} [Field F] [CommRing R]

def mk (n : ℕ) (a : Fin n → F) : F[X] := X ^ n + ∑ i : Fin n, C (a i) * X ^ (i : ℕ)

theorem coeff_mk (n : ℕ) (a : Fin n → F) (i : Fin n) : (mk n a).coeff i = a i := by
  unfold mk
  rw [coeff_add, coeff_X_pow, if_neg (by omega), zero_add, finset_sum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [if_neg]
    intro h; exact hj (Fin.ext h.symm)
  · simp

end HasseDavenportLift
end G
end PadicSections
