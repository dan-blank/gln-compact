import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Jets.Defs
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.CyclotomicRadii
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.HodgeTateJets.TorsionPointRelations
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.WeierstrassInvariant.LatticeLowerBound
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.ComponentLemmas
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.TorsionPointNormalForm.TaylorCoefficients
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.PowerSeriesAction

namespace AbsoluteGrothendieck.MultivariableSenOperator.J

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries
  Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem rho_mem_admissibleNormRadii₂ (m : ℕ) : torsionPointRadius p m ∈ admissibleNormRadii ℂ_[p] p := by
  have hp : p.Prime := Fact.out
  have hP : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hP0 : (0 : ℝ) < p := by linarith
  set N : ℕ := p ^ (m + 1) * (p - 1) with hN
  have hN0 : 0 < N := Nat.mul_pos (pow_pos hp.pos _) (Nat.sub_pos_of_lt hp.one_lt)
  have hNr : ((N : ℕ) : ℝ) = (p : ℝ) ^ (m + 1) * ((p : ℝ) - 1) := by
    rw [hN, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by
    have h1 : 2 ≤ p ^ (m + 1) := le_trans hp.two_le (Nat.le_self_pow (Nat.succ_ne_zero m) p)
    have h2 : 1 ≤ p - 1 := Nat.le_sub_of_add_le hp.two_le
    have : 2 ≤ N := by rw [hN]; nlinarith
    exact_mod_cast this
  refine ⟨?_, AbsoluteGrothendieck.SenDataFromTilt.J.torsionPointRadius_lt_one m, ?_⟩
  · unfold torsionPointRadius
    apply Real.rpow_le_rpow_of_exponent_le hP.le
    rw [← hNr, neg_div]
    apply neg_le_neg
    exact one_div_le_one_div_of_le (by norm_num) hN2
  · obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (p : ℂ_[p]) hN0
    refine ⟨a, ?_⟩
    have h1 : ‖a‖ ^ N = (p : ℝ)⁻¹ := by rw [← norm_pow, ha, (rankOneBaseCp p).norm_p]
    have h0 : 0 ≤ ‖a‖ := norm_nonneg _
    have hNr0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN0
    calc ‖a‖ = (‖a‖ ^ N) ^ ((1 : ℝ) / (N : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h0, mul_one_div_cancel hNr0.ne', Real.rpow_one]
      _ = torsionPointRadius p m := by
          rw [h1, torsionPointRadius, Real.inv_rpow hP0.le, ← hNr, neg_div, Real.rpow_neg hP0.le]

theorem exists_le_rho_of_lt_one {x : ℝ} (hx : x < 1) : ∃ m, x ≤ torsionPointRadius p m := by
  obtain ⟨m, hm⟩ := ((AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.tendsto_cyclotomicRadius_one (p := p)).eventually (lt_mem_nhds hx)).exists
  exact ⟨m, hm.le⟩

end

end AbsoluteGrothendieck.MultivariableSenOperator.J
