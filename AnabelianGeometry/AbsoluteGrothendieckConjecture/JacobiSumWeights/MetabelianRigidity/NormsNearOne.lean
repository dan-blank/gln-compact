import AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.TorsionValues.WeightZero.DiscSubgroup

namespace AbsoluteGrothendieck.JacobiSumWeightsMetabelianRigidity.B

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅ Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem norm_sub_one_pow_le_inv_p_of_root_of_unity {ξ : ℂ_[p]} {m : ℕ} (h : ξ ^ (p ^ m) = 1) :
    ‖ξ - 1‖ ≤ 1 ∧ ‖ξ - 1‖ ^ (p ^ m) ≤ (p : ℝ)⁻¹ := by
  have hp := (Fact.out : p.Prime)
  have hN : 0 < p ^ m := pow_pos hp.pos m
  have hξ : ‖ξ‖ = 1 := by
    have := congrArg norm h
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN.ne').1 this
  set t := ξ - 1 with ht
  have ht1 : ‖t‖ ≤ 1 := by
    calc ‖t‖ = ‖ξ + -1‖ := by rw [ht, sub_eq_add_neg]
      _ ≤ max ‖ξ‖ ‖(-1 : ℂ_[p])‖ := IsUltrametricDist.norm_add_le_max ξ (-1)
      _ = 1 := by rw [hξ, norm_neg, norm_one, max_self]
  refine ⟨ht1, ?_⟩
  obtain ⟨M, hM⟩ : ∃ M, p ^ m = M + 1 := ⟨p ^ m - 1, by omega⟩
  have hexp := add_pow t (1 : ℂ_[p]) (p ^ m)
  rw [show t + 1 = ξ by rw [ht]; ring, h, hM, Finset.sum_range_succ, Finset.sum_range_succ'] at hexp
  simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, Nat.sub_self,
    Nat.choose_self] at hexp
  have hmid : ‖∑ k ∈ Finset.range M, t ^ (k + 1) * ((M + 1).choose (k + 1) : ℂ_[p])‖ ≤
      (p : ℝ)⁻¹ := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k hk => ?_
    rw [Finset.mem_range] at hk
    obtain ⟨q, hq⟩ := Nat.Prime.dvd_choose_pow hp (k := k + 1) (n := m) (by omega) (by omega)
    rw [← hM, hq, Nat.cast_mul, norm_mul, norm_mul, norm_pow, norm_prime_padicComplex₅]
    have h1 : ‖t‖ ^ (k + 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) ht1
    have h2 : ‖((q : ℕ) : ℂ_[p])‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one ℂ_[p] q
    have h3 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
    calc ‖t‖ ^ (k + 1) * ((p : ℝ)⁻¹ * ‖((q : ℕ) : ℂ_[p])‖) ≤ 1 * ((p : ℝ)⁻¹ * 1) := by
          gcongr
      _ = (p : ℝ)⁻¹ := by ring
  have htN : t ^ (M + 1) =
      -∑ k ∈ Finset.range M, t ^ (k + 1) * ((M + 1).choose (k + 1) : ℂ_[p]) := by
    linear_combination (-1 : ℂ_[p]) * hexp
  rw [hM, ← norm_pow, htN, norm_neg]
  exact hmid

end

end AbsoluteGrothendieck.JacobiSumWeightsMetabelianRigidity.B
