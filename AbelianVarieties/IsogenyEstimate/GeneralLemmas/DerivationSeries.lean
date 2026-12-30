import AbelianVarieties.IsogenyEstimate.GeneralLemmas.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.G.LegendreParameterAndFactorials

open Finset PowerSeries

theorem iter_leibniz {A : Type} [CommRing A] (D : Derivation ℤ A A) (n : ℕ) (a b : A) :
    (⇑D)^[n] (a * b) =
      ∑ ij ∈ antidiagonal n, n.choose ij.1 • ((⇑D)^[ij.1] a * (⇑D)^[ij.2] b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (M := A) (fun i j => (⇑D)^[i] a * (⇑D)^[j] b) n]
    simp only [Function.iterate_succ_apply', ih, map_sum, map_nsmul, Derivation.leibniz,
      smul_eq_mul, nsmul_add, sum_add_distrib]
    congr 1
    refine sum_congr rfl fun ij hij => ?_
    rw [n.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm, mul_comm]

theorem choose_fac {O : Type} [CommRing O] (i j : ℕ) :
    ((i + j).choose i : O) * (Nat.factorial i : O) * (Nat.factorial j : O) =
      (Nat.factorial (i + j) : O) := by
  rw [Nat.choose_symm_add]
  have h := congrArg (fun n : ℕ => (n : O)) (Nat.add_choose_mul_factorial_mul_factorial i j)
  push_cast at h
  exact h

end IsogenyEstimate.G.LegendreParameterAndFactorials
