import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.HodgeTateJets.EigenvalueEquation
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.HodgeTateJets.GaloisActionTorsionPoint

namespace AbsoluteGrothendieck.SenDataFromTilt.J

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenOperatorRankOne.TorsionPointNormalForm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Two
  MvPowerSeries Filter Topology Matrix

noncomputable section

variable {p : ℕ} [Fact p.Prime]

section Rad

theorem torsionPointRadius_pos (n : ℕ) : 0 < torsionPointRadius p n :=
  Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _

theorem torsionPointRadius_lt_one (n : ℕ) : torsionPointRadius p n < 1 := by
  unfold torsionPointRadius
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  apply Real.rpow_lt_one_of_one_lt_of_neg hp1
  have hP : 0 < (p : ℝ) ^ (n + 1) * ((p : ℝ) - 1) :=
    mul_pos (pow_pos (by linarith) _) (by linarith)
  exact div_neg_of_neg_of_pos (by norm_num) hP

end Rad

end

end AbsoluteGrothendieck.SenDataFromTilt.J
