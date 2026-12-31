import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AffineCurveAndLocalFields.KummerExponents
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AffineCurveAndLocalFields.KummerExtension

namespace ProPGrothendieck.CurvesOverTowers
open ProPGrothendieck.SenTheoryCharts AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Res NormedSpace Filter Topology
variable {p : ℕ} [Fact p.Prime]
@[reducible] noncomputable def ratSMulPadicComplex : SMul ℚ ℂ_[p] := Algebra.toSMul
@[reducible] noncomputable def ratModulePadicComplex : Module ℚ ℂ_[p] := Algebra.toModule
attribute [local instance high] ratSMulPadicComplex ratModulePadicComplex
theorem tendsto_prime_pow_zero : Tendsto (fun j : ℕ => (p : ℂ_[p]) ^ j) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by rw [padicComplex_norm_prime₄]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt))
theorem tendsto_pow_prime_pow_one_of_norm_sub_one_lt_one {u : ℂ_[p]} (h : ‖u - 1‖ < 1) : Tendsto (fun j : ℕ => u ^ p ^ j) atTop (𝓝 1) := by
  have p1 : ‖(p : ℂ_[p])‖ < 1 := by rw [padicComplex_norm_prime₄]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have nu : ‖u‖ ≤ 1 := by simpa using (IsUltrametricDist.norm_add_le_max (u - 1) 1).trans (max_le h.le norm_one.le)
  set θ := max ‖u - 1‖ ‖(p : ℂ_[p])‖
  have t0 : 0 ≤ θ := le_max_of_le_left (norm_nonneg _)
  have b j : ‖u ^ p ^ j - 1‖ ≤ θ ^ j := by
    induction j with
    | zero => simpa using h.le
    | succ j ih =>
      have e : ∑ i ∈ Finset.range p, (u ^ p ^ j) ^ i = ∑ i ∈ Finset.range p, (u ^ (p ^ j * i) - 1 ^ (p ^ j * i)) + p := by simp [pow_mul]
      rw [pow_succ, pow_mul, ← geom_sum_mul, norm_mul, pow_succ', e]
      exact mul_le_mul ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max_right _ (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => norm_pow_sub_pow_le_of_norm_le_one nu norm_one.le _))) ih (norm_nonneg _) t0
  exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) b (tendsto_pow_atTop_nhds_zero_of_lt_one t0 (max_lt h p1)))
theorem exists_norm_smul_pow_sub_one_lt {z : ℂ_[p]} (h : z ≠ 0) : ∃ (a : ℕ) (q : ℚ), a ≠ 0 ∧ ‖q • z ^ a - 1‖ < 1 := by
  have ap {z : ℂ_[p]} (h : z ≠ 0) : ∃ b : Qb p, ‖z - b‖ < ‖z‖ ∧ ‖b‖ = ‖z‖ := by
    obtain ⟨b, hb⟩ := UniformSpace.Completion.denseRange_coe.exists_dist_lt z (norm_pos_iff.2 h)
    rw [dist_eq_norm] at hb
    refine ⟨b, hb, (norm_algebraMap' ℂ_[p] b).symm.trans ?_⟩
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := z) (y := -(z - b)) (by rw [norm_neg]; exact hb.ne')
    rw [norm_neg, max_eq_left hb.le] at this
    rw [← this]; congr 1; simp; rfl
  obtain ⟨b, -, hb⟩ := ap h
  have i := Algebra.IsIntegral.isIntegral (R := ℚ_[p]) b
  have d0 := (minpoly.natDegree_pos i).ne'
  have c0 := minpoly.coeff_zero_ne_zero i (fun e => h (norm_eq_zero.1 (by rw [← hb, e, norm_zero])))
  have e : ‖z‖ ^ (minpoly ℚ_[p] b).natDegree = ‖(minpoly ℚ_[p] b).coeff 0‖ := by
    rw [← hb, show ‖b‖ = _ from spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow ℚ_[p] _ b, one_div, Real.rpow_inv_natCast_pow (norm_nonneg _) d0]
  have n1 : ‖((p : ℚ) ^ (-((minpoly ℚ_[p] b).coeff 0).valuation)) • z ^ (minpoly ℚ_[p] b).natDegree‖ = 1 := by
    rw [Rat.smul_def, norm_mul, norm_pow, e, Padic.norm_eq_zpow_neg_valuation c0, Rat.cast_zpow, norm_zpow, Rat.cast_natCast, padicComplex_norm_prime₄, ← mul_zpow, inv_mul_cancel₀ (NeZero.ne _), one_zpow]
  obtain ⟨c, hc, nc⟩ := ap (norm_ne_zero_iff.1 (n1.trans_ne one_ne_zero))
  obtain ⟨m, m0, -, hm⟩ := residuesInFiniteFields_holds c (nc.trans n1)
  refine ⟨_ * m, ((p : ℚ) ^ (-((minpoly ℚ_[p] b).coeff 0).valuation)) ^ m, mul_ne_zero d0 m0.ne', ?_⟩
  rw [pow_mul, ← smul_pow, ← sub_add_sub_cancel _ ((c : ℂ_[p]) ^ m)]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ((norm_pow_sub_pow_le_of_norm_le_one n1.le ((norm_algebraMap' ℂ_[p] c).trans (nc.trans n1)).le m).trans_lt (hc.trans_eq n1)) ?_)
  rwa [← norm_algebraMap' ℂ_[p], map_sub, map_pow, map_one] at hm
theorem inv_mem_of_isClosed_subalgebra (A : Subalgebra ℚ ℂ_[p]) (c : IsClosed (A : Set ℂ_[p])) (v : ℂ_[p]) (h : v ∈ A) : v⁻¹ ∈ A := by
  by_cases v0 : v = 0
  · simp [v0]
  obtain ⟨a, q, a0, e⟩ := exists_norm_smul_pow_sub_one_lt v0
  refine c.mem_of_tendsto (by simpa using (tendsto_pow_prime_pow_one_of_norm_sub_one_lt_one e).mul_const v⁻¹) (.of_forall fun j => ?_)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (mul_ne_zero a0 (NeZero.ne (p ^ j)))
  rw [smul_pow, ← pow_mul, hn, pow_succ, smul_mul_assoc, mul_inv_cancel_right₀ v0]
  exact A.smul_mem (A.pow_mem h n) _
end ProPGrothendieck.CurvesOverTowers
