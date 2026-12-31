import AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.TwoTateTwists.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.HodgeTateJets.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.TorsionPointNormalForm.TaylorCoefficients
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.DifferenceQuotients.Operators
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.LeafBundle.Main

namespace AbsoluteGrothendieck.AbelRelationTateTwists.U

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄
  MvPowerSeries

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime]

theorem levelRadius_pos₃ (n : ℕ) : 0 < torsionPointRadius p n := by
  unfold torsionPointRadius; exact Real.rpow_pos_of_pos (by exact_mod_cast hp.out.pos) _

theorem levelRadius_lt_one (n : ℕ) : torsionPointRadius p n < 1 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  unfold torsionPointRadius
  apply Real.rpow_lt_one_of_one_lt_of_neg hp1
  have : (0 : ℝ) < (p : ℝ) ^ (n + 1) * ((p : ℝ) - 1) := by
    have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    positivity
  exact div_neg_of_neg_of_pos (by norm_num) this

variable {m : ℕ} (Fd : gaussCompletedField p m)

end

end AbsoluteGrothendieck.AbelRelationTateTwists.U
