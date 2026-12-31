import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.EigenRelationStatement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.ValueAtZero
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.PolydiscOperator
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SecondMoment.TorsionPointStabilizer

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SenOperatorDepthTwo MvPowerSeries Matrix

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem isSemilinearModuleData_rank_one {h R : ℕ} {H : Subgroup (padicInertiaSubgroup p)}
    {a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]} {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)}
    (hMod : isSemilinearModuleData p H a U) :
    isSemilinearModuleData p H a (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p h))) := by
  refine ⟨hMod.1, hMod.2.1, hMod.2.2.1, ?_, ?_⟩
  · intro σ _ τ _
    have h0 : galoisSubst p a σ 0 = 0 := by rw [galoisSubst_ringHom]; exact map_zero _
    have h1 : galoisSubst p a σ 1 = 1 := by rw [galoisSubst_ringHom]; exact map_one _
    rw [Matrix.map_one _ h0 h1, mul_one]
  · intro k
    exact Filter.Eventually.of_forall fun σ _ i j => by rw [sub_self]; exact zero_mem _

theorem senMatrixAt_zero {h R : ℕ} (c : ℂ_[p])
    (Th : Fin R × (Fin h →₀ ℕ) → Fin R × (Fin h →₀ ℕ) → ℂ_[p]) :
    senMatrixAt p c 0 Th = senMatrixConstTerm p Th := by
  funext i j
  simp [senMatrixAt, ev0_eq, coeff_senMatrixSeries, senMatrixConstTerm]

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Core
