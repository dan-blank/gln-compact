import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.KummerCocycle.DenseSolutions

noncomputable section

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt Filter Topology

namespace AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData

variable {p : ℕ} [hp : Fact (Nat.Prime p)]

theorem continuous_inertia_smul (σ : padicInertiaSubgroup p) : Continuous fun y : ℂ_[p] => σ • y :=
  galoisExtendCompletion_continuous (σ : padicAbsGaloisGroup p)

end AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData
