import AnabelianGeometry.AbsoluteGrothendieckConjecture.JacobiSumWeights.MetabelianRigidity.NormsNearOne
import AnabelianGeometry.AbsoluteGrothendieckConjecture.JacobiSumWeights.MetabelianRigidity.TorsionPointCharacters
import AnabelianGeometry.AbsoluteGrothendieckConjecture.JacobiSumWeights.MetabelianRigidity.EvaluationIntegral
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.RankOne.Main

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

theorem cyclotomicCharPow_ne_zero (σ : padicInertiaSubgroup p) (w : ℤ) : cyclotomicCharPow p σ w ≠ 0 := by
  intro h0
  have h := congrArg norm h0
  rw [AbsoluteGrothendieck.SenOperatorRankOne.Inst.norm_rankOneBaseCp_coe, norm_zero] at h
  exact Units.ne_zero _ (norm_eq_zero.1 h)

end

end AbsoluteGrothendieck.JacobiSumWeightsMetabelianRigidity.B
