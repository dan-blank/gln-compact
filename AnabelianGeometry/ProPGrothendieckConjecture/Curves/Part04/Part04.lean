import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part04

noncomputable section
namespace ProPGrothendieck.CurveTowers.F
open Polynomial
variable {R : Type} [CommRing R]
theorem gm_pol (S P : AddSubgroup R) (n : ℕ) (f : R[X]) (d : f.natDegree ≤ n) (h : ∀ x ∈ S, f.eval x ∈ P) (η : Fin n → R) (m : ∀ i, η i ∈ S) : n.factorial * (∏ i, η i) * f.coeff n ∈ P := by
  induction n generalizing f with
  | zero => simpa [coeff_zero_eq_eval_zero] using h 0 S.zero_mem
  | succ n ih =>
    have c : ∀ k, n ≤ k → (taylor (η 0) f - f).coeff k = (k + 1) * f.coeff (k + 1) * η 0 := fun k l => by
      rw [coeff_sub, taylor_coeff, eq_X_add_C_of_natDegree_le_one (p := hasseDeriv k f) ((natDegree_hasseDeriv_le f k).trans (by omega))]
      simp [hasseDeriv_coeff, add_comm 1 k]
    convert ih (taylor (η 0) f - f) (natDegree_le_iff_coeff_eq_zero.2 fun k l => by rw [c k l.le, coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, zero_mul])
      (fun x a => by rw [eval_sub, taylor_eval]; exact sub_mem (h _ (add_mem a (m 0))) (h x a)) (fun i => η i.succ) fun i => m _ using 1
    rw [c n le_rfl, Fin.prod_univ_succ, Nat.factorial_succ]
    push_cast
    ring
end ProPGrothendieck.CurveTowers.F
