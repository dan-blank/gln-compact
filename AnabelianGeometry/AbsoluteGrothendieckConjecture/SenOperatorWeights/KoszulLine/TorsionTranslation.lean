import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.KoszulLine.Jets
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.LeafRestrictionValues
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TorsionTranslates.Translation.CommutesWithPushforward
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.Cofinality.FoxKernel.TorsionEvaluation

namespace AbsoluteGrothendieck.OpenSubgroupModule.KoszulLine
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.TransportRankOne.Res AbsoluteGrothendieck.TransportRankOne.Fl AbsoluteGrothendieck.SenOperatorDepthTwo.E MvPowerSeries
open AbsoluteGrothendieck.L0 (shift)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ} {ζ : Fin h → ℂ_[p]}

variable {CC : Type} [NontriviallyNormedField CC] {m : ℕ}

theorem leafRestriction_mem_vanishingIdeal (io : ℂ_[p] →+* CC) (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) {j : ℕ} {g : padicComplexPowerSeries p h}
    (hg : ∀ I, Finsupp.degree I < j → coeff I g = 0) : onL io β g ∈ k1_J m CC j := by
  rw [k1_J_mem, ← k1_ord_iff]
  refine le_trans ?_ (le_order_subst (onL_hs β) _)
  refine le_trans ((nat_le_order hg).trans (le_order_map io)) (le_mul_of_one_le_left' (le_iInf fun l => ?_))
  rw [one_le_order_iff_constCoeff_eq_zero, map_sub, constantCoeff_expSeries₃, map_one, sub_self]

end
end AbsoluteGrothendieck.OpenSubgroupModule.KoszulLine
