import Mathlib

noncomputable section

namespace PadicSections
namespace K

open Polynomial

def cyclicChainPolynomial (q : ℕ) {k : Type} [Field k] (a : ℕ → k) : ℕ → k[X]
  | 0 => C (a 0) * X ^ q
  | (i+1) => (cyclicChainPolynomial q a i) ^ q + C (a (i+1)) * X ^ q

theorem eval_cyclicChainPolynomial_zero (q : ℕ) {k : Type} [Field k] (a : ℕ → k) (x : k) :
    (cyclicChainPolynomial q a 0).eval x = a 0 * x ^ q := by simp [cyclicChainPolynomial]

theorem eval_succ (q : ℕ) {k : Type} [Field k] (a : ℕ → k) (i : ℕ) (x : k) :
    (cyclicChainPolynomial q a (i+1)).eval x = ((cyclicChainPolynomial q a i).eval x) ^ q + a (i+1) * x ^ q := by
  simp [cyclicChainPolynomial]

theorem natDegree_cyclicChainPolynomial (q : ℕ) {k : Type} [Field k] (hq : 2 ≤ q) (a : ℕ → k)
    (ha : a 0 ≠ 0) (i : ℕ) : (cyclicChainPolynomial q a i).natDegree = q ^ (i+1) := by
  induction i with
  | zero => simp [cyclicChainPolynomial, natDegree_C_mul_X_pow q (a 0) ha]
  | succ i ih =>
    have h1 : ((cyclicChainPolynomial q a i) ^ q).natDegree = q ^ (i+2) := by
      rw [natDegree_pow, ih]; ring
    have h2 : (C (a (i+1)) * X ^ q).natDegree ≤ q := natDegree_C_mul_X_pow_le _ _
    have h3 : q < q ^ (i+2) := by
      calc q = q ^ 1 := (pow_one q).symm
        _ < q ^ (i+2) := Nat.pow_lt_pow_right (by omega) (by omega)
    show ((cyclicChainPolynomial q a i) ^ q + C (a (i+1)) * X ^ q).natDegree = q ^ (i+1+1)
    rw [natDegree_add_eq_left_of_natDegree_lt (by omega), h1]

end K
end PadicSections
