import Mathlib
import Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Statement
set_option autoImplicit false
open Polynomial Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.UnramifiedParameterAlgebra
open LocalCorrespondence.LF

theorem reverse_lin {R : Type} [CommRing R] [IsDomain R] (r : R) : (X - C r).reverse = 1 - C r * X := by
  rw [Polynomial.reverse, natDegree_X_sub_C]
  ext k
  rw [coeff_reflect]
  rcases k with _ | _ | k
  · rw [Polynomial.revAt_le zero_le_one]; simp [coeff_sub, coeff_X, coeff_C]
  · rw [Polynomial.revAt_le le_rfl]; simp [coeff_sub, coeff_X, coeff_C, coeff_one]
  · rw [Polynomial.revAt_eq_self_of_lt (by omega)]; simp [coeff_sub, coeff_X, coeff_C, coeff_one]

theorem reverse_prod {R : Type} [CommRing R] [IsDomain R] (a : Multiset R) :
    (a.map fun r => X - C r).prod.reverse = (a.map fun r => 1 - C r * X).prod := by
  induction a using Multiset.induction with
  | empty => rw [Multiset.map_zero, Multiset.map_zero, Multiset.prod_zero, ← C_1, reverse_C]
  | cons r a ih => rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons,
      reverse_mul_of_domain, ih, reverse_lin]

theorem charpolyRev_roots {L : Type} [Field L] [IsAlgClosed L] {n : ℕ} (M : Matrix (Fin n) (Fin n) L) :
    M.charpolyRev = (M.charpoly.roots.map fun r => 1 - C r * X).prod := by
  rw [← Matrix.reverse_charpoly, ← reverse_prod]
  exact congrArg reverse ((IsAlgClosed.splits M.charpoly).eq_prod_roots_of_monic M.charpoly_monic)

variable {x : LocalCorrespondence.LF} {n : ℕ}

end ArtinGaloisProofs.UnramifiedParameterAlgebra
