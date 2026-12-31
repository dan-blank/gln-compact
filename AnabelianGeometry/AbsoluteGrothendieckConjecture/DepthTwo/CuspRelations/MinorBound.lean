import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.CuspRelations

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.D AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.SenOperatorDepthTwo.K MvPowerSeries Matrix

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem evalCpPowerSeries_C {n : ℕ} (z : Fin n → ℂ_[p]) (a : ℂ_[p]) : evalCpPowerSeries p z (C a) = a := by
  classical
  unfold evalCpPowerSeries
  rw [tsum_eq_single 0 fun M hM => by rw [coeff_C, if_neg hM, zero_mul]]
  simp

theorem evalCpPowerSeries_directionalDerivation {n : ℕ} {r : ℝ} (hr : 0 < r) {z : Fin n → ℂ_[p]} (hz : ∀ m, ‖z m‖ ≤ r)
    (y : Fin n → ℂ_[p]) {f : MvPowerSeries (Fin n) ℂ_[p]} (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] n r) :
    evalCpPowerSeries p z (directionalDerivation p y f) = ∑ i, y i * evalCpPowerSeries p z (invariantDerivationPadicComplex p i f) := by
  have key := co_ev_sum p hz Finset.univ (fun i => C (y i)) (fun i => invariantDerivationPadicComplex p i f)
    (fun i => isRestricted_C _ (y i)) (fun i => invariantDerivation_mem_tateAlgebraEqualRadius p hr hf i)
  unfold directionalDerivation
  simp only [smul_eq_C_mul]
  rw [key.2]
  simp only [evalCpPowerSeries_C]

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Core
