import ForMathlib.Derivation.Taylor
import ForMathlib.Elimination.Root.Basic
import ForMathlib.NumberField.Place.Average
import ForMathlib.Polynomial.Divisibility.Relations
later_mathlib

open MvPolynomial Set

namespace Size

variable {R : Type*} [CommRing R] {κ τ : Type*} [Fintype κ]
variable {σ : GrowthScale} {s g : ℕ}

section Ring

variable {S : Set R} {a : R}

theorem iterate_derivative_mem_smallPolyValues {P : Polynomial R}
    (hP : P ∈ smallPolyValues g (insert Polynomial.X (Polynomial.C '' S))) (l : ℕ) :
    Polynomial.derivative^[l] P ∈
      smallPolyValues (g * (g + 3)) (insert Polynomial.X (Polynomial.C '' S)) := by
  have degree : P.natDegree ≤ g := natDegree_le_of_mem_smallPolyValues hP
  have coeff (i) : (Polynomial.derivative^[l] P).coeff i ∈ smallPolyValues (g * g + g) S := by
    rw [Polynomial.coeff_iterate_derivative, nsmul_eq_mul]
    obtain le | lt := le_or_gt (i + l) g
    · refine mul_mem_smallPolyValues_add (natCast_mem_smallPolyValues_of_le_two_pow ?_)
        (polynomial_coeff_mem_smallPolyValues hP _)
      grw [Nat.descFactorial_le_pow, le, Nat.pow_le_two_pow_mul, le_of_add_le_right le]
    · simp [P.coeff_eq_zero_of_natDegree_lt (degree.trans_lt lt), zero_mem_smallPolyValues]
  exact smallPolyValues_mono (by lia) subset_rfl <| polynomial_mem_smallPolyValues_of_coeff
    ((P.natDegree_iterate_derivative l).trans (tsub_le_self.trans degree)) coeff

theorem iterate_derivative_mem_smallPolyValues_add_two {P : Polynomial R}
    (hP : P ∈ smallPolyValues (σ s) (insert Polynomial.X (Polynomial.C '' S))) (l : ℕ) :
    Polynomial.derivative^[l] P ∈
      smallPolyValues (σ (s + 2)) (insert Polynomial.X (Polynomial.C '' S)) :=
  have size : σ s * (σ s + 3) ≤ σ (s + 2) :=
    calc σ s * (σ s + 3) ≤ σ s * σ s * (σ s * σ s) := by
          nlinarith [σ.two_le s, Nat.pow_le_pow_left (σ.two_le s) 2]
      _ ≤ σ (s + 2) := GrowthScale.mul_le (σ.mul_self_le s) (σ.mul_self_le s)
  smallPolyValues_mono size subset_rfl (iterate_derivative_mem_smallPolyValues hP l)

end Ring

section Domain

variable [IsDomain R] [CharZero R] {S : Set R} {a : R}

theorem exists_isRoot_derivative_ne_zero (ha : a ∈ smallRoots (σ s) S) :
    ∃ P ∈ smallPolyValues (σ (s + 2)) (insert Polynomial.X (Polynomial.C '' S)),
      P.IsRoot a ∧ ¬ P.derivative.IsRoot a := by
  obtain ⟨P, hP, ne, root⟩ := ha
  obtain ⟨m, hm : P.rootMultiplicity a = m + 1⟩ :=
    Nat.exists_eq_add_one.2 ((P.rootMultiplicity_pos ne).2 root)
  refine ⟨_, iterate_derivative_mem_smallPolyValues_add_two hP m,
    Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity (by omega), ?_⟩
  rw [← Function.iterate_succ_apply' Polynomial.derivative, Nat.succ_eq_add_one, ← hm,
    Polynomial.IsRoot, Polynomial.eval_iterate_derivative_rootMultiplicity]
  simpa [Nat.factorial_ne_zero] using P.eval_divByMonic_pow_rootMultiplicity_ne_zero a ne

end Domain

end Size
