import AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.Statements.IntermediateStatements

namespace AbsoluteGrothendieck.SecondMomentModules.Pure

noncomputable section
variable (p : ℕ) [hp : Fact p.Prime]

theorem padicInt_norm_eq_of_norm_sub_lt {a b : ℤ_[p]} (h : ‖a - b‖ < ‖b‖) : ‖a‖ = ‖b‖ := by
  have h1 : ‖a‖ ≤ max ‖a - b‖ ‖b‖ := by
    have := PadicInt.nonarchimedean (a - b) b
    rwa [sub_add_cancel] at this
  have h2 : ‖b‖ ≤ max ‖b - a‖ ‖a‖ := by
    have := PadicInt.nonarchimedean (b - a) a
    rwa [sub_add_cancel] at this
  rw [norm_sub_rev] at h2
  rcases le_max_iff.1 h2 with h3 | h3
  · exact absurd h3 (not_le.2 h)
  · exact le_antisymm (by rw [max_eq_right h.le] at h1; exact h1) h3

theorem prime_zpow_neg_two_lt_inv_lt_one : (p : ℝ) ^ (-2 : ℤ) < (p : ℝ)⁻¹ ∧ (p : ℝ)⁻¹ < 1 ∧ 0 < (p : ℝ) ^ (-2 : ℤ) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  have e : (p : ℝ) ^ (-2 : ℤ) = ((p : ℝ) ^ 2)⁻¹ := by rw [zpow_neg]; norm_cast
  rw [e]
  refine ⟨?_, inv_lt_one_of_one_lt₀ (by linarith), by positivity⟩
  exact inv_strictAnti₀ (by positivity) (by nlinarith)

theorem padicInt_norm_pow_sub_one_le₃ (q : ℤ_[p]) (n : ℕ) : ‖q ^ n - 1‖ ≤ ‖q - 1‖ := by
  rw [← geom_sum_mul, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)

theorem geom_sub (q : ℤ_[p]) (n : ℕ) :
    ‖(∑ i ∈ Finset.range n, q ^ i) - (n : ℤ_[p])‖ ≤ ‖q - 1‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : (∑ i ∈ Finset.range (n + 1), q ^ i) - ((n + 1 : ℕ) : ℤ_[p]) =
        ((∑ i ∈ Finset.range n, q ^ i) - (n : ℤ_[p])) + (q ^ n - 1) := by
      rw [Finset.sum_range_succ]; push_cast; ring
    rw [e]
    exact (PadicInt.nonarchimedean _ _).trans (max_le ih (padicInt_norm_pow_sub_one_le₃ p q n))

theorem padicInt_norm_natCast_eq_one_of_not_dvd₂ {n : ℕ} (h : ¬ p ∣ n) : ‖(n : ℤ_[p])‖ = 1 := by
  refine le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun h1 => h ?_)
  have := (PadicInt.norm_int_lt_one_iff_dvd (p := p) (n : ℤ)).1 (by exact_mod_cast h1)
  exact_mod_cast this

theorem padicInt_norm_pow_sub_one_eq_mul (n : ℕ) : ∀ q : ℤ_[p], ‖q - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ) →
    ‖q ^ n - 1‖ = ‖(n : ℤ_[p])‖ * ‖q - 1‖ := by
  obtain ⟨b1, b2, b3⟩ := prime_zpow_neg_two_lt_inv_lt_one p
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro q hq
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    by_cases hd : p ∣ n
    · obtain ⟨m, rfl⟩ := hd
      have hm : m < p * m := by
        have : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
        nlinarith [hp.out.two_le]
      have hS : ‖∑ i ∈ Finset.range p, q ^ i‖ = ‖(p : ℤ_[p])‖ := by
        refine padicInt_norm_eq_of_norm_sub_lt p (lt_of_le_of_lt ((geom_sub p q p).trans hq) ?_)
        rw [PadicInt.norm_p]; exact b1
      have hqp : ‖q ^ p - 1‖ = ‖(p : ℤ_[p])‖ * ‖q - 1‖ := by
        rw [← geom_sum_mul, norm_mul, hS]
      have hqp2 : ‖q ^ p - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ) := by
        rw [hqp]
        exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans hq
      rw [pow_mul, ih m hm (q ^ p) hqp2, hqp, Nat.cast_mul, norm_mul]
      ring
    · have h1 := padicInt_norm_natCast_eq_one_of_not_dvd₂ p hd
      have hS : ‖∑ i ∈ Finset.range n, q ^ i‖ = ‖(n : ℤ_[p])‖ := by
        refine padicInt_norm_eq_of_norm_sub_lt p (lt_of_le_of_lt ((geom_sub p q n).trans hq) ?_)
        rw [h1]; exact b1.trans b2
      rw [← geom_sum_mul, norm_mul, hS]

end
end AbsoluteGrothendieck.SecondMomentModules.Pure
