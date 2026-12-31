import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.FontaineTheta.KernelGenerator
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.KummerExtension.CocycleExtension

namespace AbsoluteGrothendieck.CyclotomicCharacterPeriods
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.T1 Polynomial
noncomputable section
variable (p : ℕ) [hp : Fact p.Prime] (k : ℕ)

abbrev wittTiltIntegers : Type := WittVector p (TiltIntegers p)

end
end AbsoluteGrothendieck.CyclotomicCharacterPeriods
