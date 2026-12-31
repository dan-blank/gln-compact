import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Statement.Defs
import AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.Example.ActionOnGroupAlgebra

namespace AbsoluteGrothendieck.MultivariableSenOperator.WeightOneAssembly

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.LeafBundles.LeafBundleExample MvPowerSeries

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def maxIdealPowBoundIdeal (h k : ℕ) : Ideal (padicIntMvPowerSeries p h) where
  carrier := {f | ∀ I : Fin h →₀ ℕ, ‖coeff I f‖ ≤ (p : ℝ) ^ (-((k - I.degree : ℕ) : ℤ))}
  zero_mem' := by intro I; simp
  add_mem' := by
    intro a b ha hb I
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ha I) (hb I))
  smul_mem' := by
    intro c f hf I
    rw [smul_eq_mul, coeff_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun x hx => ?_
    rw [norm_mul]
    have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    have hb : x.2.degree ≤ I.degree := by
      rw [← hx', map_add]; omega
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
    calc ‖coeff x.1 c‖ * ‖coeff x.2 f‖ ≤ 1 * (p : ℝ) ^ (-((k - x.2.degree : ℕ) : ℤ)) :=
          mul_le_mul (PadicInt.norm_le_one _) (hf _) (norm_nonneg _) zero_le_one
      _ ≤ (p : ℝ) ^ (-((k - I.degree : ℕ) : ℤ)) := by
          rw [one_mul]
          exact zpow_le_zpow_right₀ hp1 (by omega)

theorem maxIdealPowBoundIdeal_zero (h : ℕ) : (⊤ : Ideal (padicIntMvPowerSeries p h)) ≤ maxIdealPowBoundIdeal p h 0 := by
  intro f _ I
  simpa using PadicInt.norm_le_one _

theorem mul_C_p_mem_maxIdealPowBoundIdeal_succ {h k : ℕ} {x : padicIntMvPowerSeries p h} (hx : x ∈ maxIdealPowBoundIdeal p h k) :
    x * MvPowerSeries.C (p : ℤ_[p]) ∈ maxIdealPowBoundIdeal p h (k + 1) := by
  intro I
  rw [coeff_mul_C, norm_mul]
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hp0 : (0 : ℝ) < p := by linarith
  have hnp : ‖(p : ℤ_[p])‖ = (p : ℝ)⁻¹ := PadicInt.norm_p
  rw [hnp]
  calc ‖coeff I x‖ * (p : ℝ)⁻¹ ≤ (p : ℝ) ^ (-((k - I.degree : ℕ) : ℤ)) * (p : ℝ) ^ (-1 : ℤ) := by
        rw [zpow_neg_one]
        exact mul_le_mul_of_nonneg_right (hx I) (by positivity)
    _ = (p : ℝ) ^ (-((k - I.degree : ℕ) : ℤ) + -1) := (zpow_add₀ hp0.ne' _ _).symm
    _ ≤ (p : ℝ) ^ (-((k + 1 - I.degree : ℕ) : ℤ)) := zpow_le_zpow_right₀ hp1 (by omega)

theorem mul_X_mem_maxIdealPowBoundIdeal_succ {h k : ℕ} {x : padicIntMvPowerSeries p h} (hx : x ∈ maxIdealPowBoundIdeal p h k) (i : Fin h) :
    x * MvPowerSeries.X i ∈ maxIdealPowBoundIdeal p h (k + 1) := by
  intro I
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  rw [X_def, coeff_mul_monomial]
  split_ifs with hle
  · rw [mul_one]
    refine (hx _).trans (zpow_le_zpow_right₀ hp1 ?_)
    have hd : (I - Finsupp.single i 1).degree + 1 = I.degree := by
      conv_rhs => rw [← tsub_add_cancel_of_le hle]
      rw [map_add, Finsupp.degree_single]
    omega
  · simp

theorem mul_mem_maxIdealPowBoundIdeal_succ {h k : ℕ} {x : padicIntMvPowerSeries p h} (hx : x ∈ maxIdealPowBoundIdeal p h k) {y : padicIntMvPowerSeries p h}
    (hy : y ∈ padicSeriesMaximalIdeal p h) : x * y ∈ maxIdealPowBoundIdeal p h (k + 1) := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    rcases hy with rfl | ⟨i, rfl⟩
    · exact mul_C_p_mem_maxIdealPowBoundIdeal_succ p hx
    · exact mul_X_mem_maxIdealPowBoundIdeal_succ p hx i
  | zero => rw [mul_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
  | smul c a _ ha =>
    rw [smul_eq_mul, mul_left_comm]
    exact Ideal.mul_mem_left _ _ ha

theorem maxIdeal_pow_le_maxIdealPowBoundIdeal (h k : ℕ) : padicSeriesMaximalIdeal p h ^ k ≤ maxIdealPowBoundIdeal p h k := by
  induction k with
  | zero => rw [pow_zero, Ideal.one_eq_top]; exact maxIdealPowBoundIdeal_zero p h
  | succ k ih =>
    rw [pow_succ]
    exact Ideal.mul_le.mpr fun x hx y hy => mul_mem_maxIdealPowBoundIdeal_succ p (ih hx) hy

variable {p}

theorem finsupp_prod_const_pow_eq_pow_degree {g : ℕ} (r : ℝ) (I : Fin g →₀ ℕ) :
    I.prod (fun (_ : Fin g) (e : ℕ) => r ^ e) = r ^ I.degree := by
  rw [Finsupp.prod_pow, Finset.prod_pow_eq_pow_sum, Finsupp.degree_eq_sum]

end

end AbsoluteGrothendieck.MultivariableSenOperator.WeightOneAssembly
