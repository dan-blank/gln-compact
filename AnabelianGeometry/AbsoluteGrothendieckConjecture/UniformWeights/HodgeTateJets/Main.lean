import AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.HodgeTateJets.Basic
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Restriction.Main

namespace AbsoluteGrothendieck.UniformWeights.Jet
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.T0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem continuous_action_apply₃ {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] {ρ : H0 →* MulAut F}
    (hA : isJointlyContinuousAction p H0 F ρ) (σ : H0) : Continuous (ρ σ) :=
  hA.comp (continuous_const.prodMk continuous_id)

end
end AbsoluteGrothendieck.UniformWeights.Jet
