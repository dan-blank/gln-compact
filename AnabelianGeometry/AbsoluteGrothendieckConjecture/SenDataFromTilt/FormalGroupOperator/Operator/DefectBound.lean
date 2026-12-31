import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.Operator.BoundedDerivative
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.DifferenceQuotients.Operators

namespace AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt
  AbsoluteGrothendieck.SenDataFromTilt.Arch MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {R : ℕ}

variable (p R) in
def isCoeffIsometryAt (c : ℂ_[p]) : Prop :=
  ∀ v : Fin R × ℕ → ℂ_[p], tendstoZeroCofinite p v →
    (∀ i, seqToPowerSeries p c v i ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g ‖c‖) ∧
      vectorGaussNorm ‖c‖ (seqToPowerSeries p c v) = vectorSupNorm p v

variable (p R) in
def isCoeffSurjectiveAt (c : ℂ_[p]) : Prop :=
  ∀ f : Fin R → (rankOneBaseCp p).PS, (∀ i, f i ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g ‖c‖) →
    ∃ v, tendstoZeroCofinite p v ∧ seqToPowerSeries p c v = f

variable (p) in
def logEulerDerivBoundedBy (hp3 : 3 ≤ p) (r Csd : ℝ) : Prop :=
  ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r,
    (multFormalGroupFunctions p hp3).sF * (multFormalGroupFunctions p hp3).ds f ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r ∧
    polyradiusGaussNorm (fun _ : Fin (rankOneBaseCp p).g => r) ((multFormalGroupFunctions p hp3).sF * (multFormalGroupFunctions p hp3).ds f) ≤
      Csd * polyradiusGaussNorm (fun _ : Fin (rankOneBaseCp p).g => r) f

end

end AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator
