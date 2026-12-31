import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.CocycleEquivariance
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.SeriesIsometry.Derivative

namespace AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt
  AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries Filter Topology Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {S : W4Base p ℂ_[p] (padicInertiaSubgroup p)} {L : LeafData S}
  (Y : leafFunctionData S L) {R : ℕ}

theorem tendstoZeroCofinite_smul (σ : padicInertiaSubgroup p) {J : Type} {v : J → ℂ_[p]} (hv : tendstoZeroCofinite p v) :
    tendstoZeroCofinite p (fun j => σ • v j) := by
  unfold tendstoZeroCofinite at *
  rw [tendsto_zero_iff_norm_tendsto_zero] at *
  exact hv.congr fun j => ((rankOneBaseCp p).isom σ (v j)).symm

theorem vnorm_smul (σ : padicInertiaSubgroup p) {J : Type} (v : J → ℂ_[p]) :
    vectorSupNorm p (fun j => σ • v j) = vectorSupNorm p v := by
  unfold vectorSupNorm
  congr 1
  funext j
  exact (rankOneBaseCp p).isom σ (v j)

end

end AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator
