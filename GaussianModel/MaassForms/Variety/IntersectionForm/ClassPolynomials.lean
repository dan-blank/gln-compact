import GaussianModel.MaassForms.Variety.Classes

namespace Maass.Cycles
open GaussianFoundations GaussianFoundations.Galois Filter Topology Varieties
open scoped Nat
noncomputable section

section Ring
variable {α A : Type*} [CommRing A]

theorem polarise_le (s : Finset α) (x : α → A) : ∀ n ≤ s.card,
    ∑ t ∈ s.powerset, (-1) ^ (s.card - t.card) * (∑ j ∈ t, x j) ^ n = if n = s.card then n ! * ∏ j ∈ s, x j else 0 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s h ih =>
    intro n l
    rw [Finset.card_insert_of_notMem h] at l ⊢
    calc _ = ∑ m ∈ .range n, (∑ t ∈ s.powerset, (-1) ^ (s.card - t.card) * (∑ j ∈ t, x j) ^ m) * x a ^ (n - m) * n.choose m := by
          simp only [Finset.sum_mul]
          rw [Finset.sum_powerset_insert h, ← Finset.sum_add_distrib, Finset.sum_comm]
          refine Finset.sum_congr rfl fun t m => ?_
          rw [Finset.mem_powerset] at m
          rw [Finset.card_insert_of_notMem (mt (@m a) h), Finset.sum_insert (mt (@m a) h), Nat.add_sub_add_right, Nat.sub_add_comm (Finset.card_le_card m),
            add_comm (x a), add_pow, Finset.sum_range_succ]
          simp [pow_succ, mul_add, Finset.mul_sum, mul_assoc]
      _ = ∑ m ∈ .range n, (if m = s.card then m ! * ∏ j ∈ s, x j else 0) * x a ^ (n - m) * n.choose m :=
          Finset.sum_congr rfl fun m o => by rw [ih m (by grind)]
      _ = _ := by
          obtain rfl | l := l.eq_or_lt
          · simp [h, Nat.factorial_succ]; ring
          · simp [l.ne]; omega

theorem sum_pow_card (s : Finset α) {x : α → A} (h : ∀ j, x j ^ 2 = 0) :
    (∑ j ∈ s, x j) ^ s.card = s.card ! * ∏ j ∈ s, x j ∧ (∑ j ∈ s, x j) ^ (s.card + 1) = 0 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    have e (n) := sq_dvd_add_pow_sub_sub (x a) (∑ j ∈ s, x j) n
    simp only [h, zero_dvd_iff, sub_sub, sub_eq_zero] at e
    simp only [Finset.sum_cons, Finset.prod_cons, Finset.card_cons, add_comm (x a), e]
    simp [ih, pow_succ _ (s.card + 1), Nat.factorial_succ]; ring

variable [Algebra ℝ A] (f : A →ₗ[ℝ] ℝ)

theorem polarise (s : Finset α) (x : α → A) : ∏ j ∈ s, x j = ∑ t ∈ s.powerset, ((-1) ^ (s.card - t.card) / s.card ! : ℝ) • (∑ j ∈ t, x j) ^ s.card := by
  simp only [div_eq_inv_mul, mul_smul, ← Finset.smul_sum]
  rw [eq_inv_smul_iff₀ (by positivity)]
  simp [Algebra.smul_def, polarise_le]

theorem hasDerivAt_line (a b c : A) (m : ℕ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => f ((a + t • b) ^ m * c)) (m * f ((a + t • b) ^ (m - 1) * (b * c))) t := by
  have e (t : ℝ) (m c) : f ((a + t • b) ^ (m + 1) * c) = f ((a + t • b) ^ m * (a * c)) + t * f ((a + t • b) ^ m * (b * c)) := by
    simp [pow_succ, mul_assoc, mul_add, add_mul]
  induction m generalizing c with
  | zero => simpa using hasDerivAt_const ..
  | succ m h =>
    simp only [e]
    refine ((h _).add ((hasDerivAt_id t).mul (h _))).congr_deriv ?_
    cases m <;> simp [e, mul_left_comm a]; ring

@[fun_prop] theorem continuous_line (a b c : A) (m : ℕ) : Continuous fun t : ℝ => f ((a + t • b) ^ m * c) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_line f a b c m t).continuousAt

end Ring

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}

end
end Maass.Cycles
