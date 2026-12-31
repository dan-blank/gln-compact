import AnabelianGeometry.AbsoluteGrothendieckConjecture.JacobiSumWeights.MetabelianRigidity.NormsNearOne
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.RankOne.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.JacobiSumWeights.Statement
import AnabelianGeometry.TameKummerData.MarkedActionsRankTwo
import AnabelianGeometry.TameKummerData.MetabelianModel.PowerSeriesExample
import AnabelianGeometry.TameKummerData.PowerSeriesIntegrality.Basic
import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.RingTheory.MvPowerSeries.Inverse
import AnabelianGeometry.TameKummerData.MagnusAlgebra.FreeProPGroupLemmas
import AnabelianGeometry.TameKummerData.MagnusAlgebra.SubstitutionCoefficients
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.EigenvectorBasis
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.WholeGroup.WeightOne
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.RankOne.LogarithmOfFactor
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.RankOne.RankThreeLemmas
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.RankOne.TriangularMatrixGroup
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.RankOne.PadicIntegerLimits
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.RankOne.CupProductInvariant

namespace AbsoluteGrothendieck.JacobiSumWeightsMetabelianRigidity.B

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅ AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.JacobiSumWeightsMetabelianRigidity

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem norm_torsion_sub_one_lt_one {ξ : ℂ_[p]} {m : ℕ} (h : ξ ^ (p ^ m) = 1) : ‖ξ - 1‖ < 1 := by
  obtain ⟨h1, h2⟩ := norm_sub_one_pow_le_inv_p_of_root_of_unity h
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rcases h1.lt_or_eq with hl | he
  · exact hl
  · rw [he, one_pow] at h2
    exact absurd h2 (not_le.2 (inv_lt_one_of_one_lt₀ hp1))

end

end AbsoluteGrothendieck.JacobiSumWeightsMetabelianRigidity.B
