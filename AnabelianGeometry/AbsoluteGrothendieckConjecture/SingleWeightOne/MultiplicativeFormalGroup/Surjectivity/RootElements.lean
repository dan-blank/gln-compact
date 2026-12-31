import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Surjectivity.RootSpectralNorm

namespace AbsoluteGrothendieck.MultivariableSenOperator.Leaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key
  MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G) (hgh : S.g = S.h)

theorem inv_pow_smul_mem_lat {a : padicRationalSpace p S.h} (ha : a ∈ S.lat 0) (n : ℕ) :
    ((p : ℚ_[p]) ^ n)⁻¹ • a ∈ S.lat n := by
  intro j
  have h := ha j
  rw [pow_zero] at h
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, norm_pow, Padic.norm_p, inv_pow, inv_inv]
  calc (p : ℝ) ^ n * ‖a j‖ ≤ (p : ℝ) ^ n * 1 := mul_le_mul_of_nonneg_left h (by positivity)
    _ = (p : ℝ) ^ n := mul_one _

theorem mono_one_pow_eq_mono_nsmul (a : padicRationalSpace p S.h) (m : ℕ) : S.mono a 1 ^ m = S.mono (m • a) 1 := by
  induction m with
  | zero => rw [pow_zero, zero_smul, mono_zero_one]
  | succ m ih => rw [pow_succ, ih, mono_mul_mono_eq, mul_one, succ_nsmul]

theorem expConvergenceRadius_rpow_le_levelRadius (N : ℕ) : expConvergenceRadius p ^ (((p : ℝ) ^ N)⁻¹) ≤ levelRadius p N := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  unfold expConvergenceRadius levelRadius
  rw [← Real.rpow_mul hp0.le]
  apply Real.rpow_le_rpow_of_exponent_le hp1.le
  have hA : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hP : (0 : ℝ) < (p : ℝ) ^ N := by positivity
  rw [Nat.cast_pow, pow_succ]
  have e1 : -(1 : ℝ) / ((p : ℝ) - 1) * ((p : ℝ) ^ N)⁻¹ = -(1 / (((p : ℝ) - 1) * (p : ℝ) ^ N)) := by
    field_simp
  have e2 : -(1 : ℝ) / ((p : ℝ) ^ N * p) = -(1 / ((p : ℝ) * (p : ℝ) ^ N)) := by
    rw [mul_comm]; ring
  rw [e1, e2, neg_le_neg_iff]
  apply one_div_le_one_div_of_le (mul_pos hA hP)
  exact mul_le_mul_of_nonneg_right (by linarith) hP.le

end

end AbsoluteGrothendieck.MultivariableSenOperator.Leaf
