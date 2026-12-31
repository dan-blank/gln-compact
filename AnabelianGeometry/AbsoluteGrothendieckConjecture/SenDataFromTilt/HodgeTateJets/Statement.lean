import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.SenData.Defs

namespace AbsoluteGrothendieck.SenDataFromTilt.J

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt
  MvPowerSeries Filter Topology Matrix

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def diffQuotientLimitZero : Prop :=
  ∀ (Hc : Subgroup (padicInertiaSubgroup p)) (c d : ℂ_[p]), IsOpen (Hc : Set (padicInertiaSubgroup p)) →
    (∀ σ ∈ Hc, inertiaCyclotomicCharVal p σ = 1 → σ • c = c) →
    Tendsto (fun σ => ‖((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ * (σ • c - c) - d‖)
      (𝓝[{σ | σ ∈ Hc ∧ inertiaCyclotomicCharVal p σ ≠ 1}] 1) (𝓝 0) → d = 0

end

end AbsoluteGrothendieck.SenDataFromTilt.J
