import Mathlib
import AnabelianGeometry.Foundations.LFunctions.UnitRootZeta.SemilinearCharpolyFixed

namespace PadicSections
namespace G
namespace CharpolyRootsOfBlocks

open Polynomial

variable {K : Type} [Field K] [IsAlgClosed K] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem charpoly_lin (A : Matrix ι ι K) : LinearMap.charpoly (Matrix.toLin' A) = A.charpoly := by
  rw [← LinearMap.charpoly_toMatrix (Matrix.toLin' A) (Pi.basisFun K ι), LinearMap.toMatrix_eq_toMatrix',
    LinearMap.toMatrix'_toLin']

theorem roots_pow (A : Matrix ι ι K) (j : ℕ) (hj : 1 ≤ j) :
    (A ^ j).charpoly.roots = A.charpoly.roots.map (· ^ j) := by
  have h := charpoly_pow_eq_prod_roots (Matrix.toLin' A) j hj
  have hp : ∀ k : ℕ, Matrix.toLin' (A ^ k) = (Matrix.toLin' A) ^ k := by
    intro k
    induction k with
    | zero => rw [pow_zero, pow_zero, Matrix.toLin'_one]; rfl
    | succ k ih => rw [pow_succ, pow_succ, Matrix.toLin'_mul, ih]; rfl
  rw [← hp, charpoly_lin, charpoly_lin] at h
  rw [h, show (fun a => X - C (a ^ j)) = (fun a => X - C a) ∘ (· ^ j) from rfl, ← Multiset.map_map,
    roots_multiset_prod_X_sub_C]

theorem psum_eq (A : Matrix ι ι K) (k : ℕ) (hk : 1 ≤ k) :
    (A.charpoly.roots.map (· ^ k)).sum = (A ^ k).trace := by
  rw [Matrix.trace_eq_sum_roots_charpoly, roots_pow A k hk]

end CharpolyRootsOfBlocks
end G
end PadicSections
