import AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.TowersToLine.InitialStep
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.GaussFields.Theorems
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.TowersToLine.QuotientLatticePoint



namespace AbsoluteGrothendieck.WeakMarkings.U.W80
open AbsoluteGrothendieck.W71 (gaussFieldIsometricEmbeddings_holds₂)
open AbsoluteGrothendieck.WeakMarkings.U.L0 AbsoluteGrothendieck.WeakMarkings.U.W71
variable (p : ℕ) [Fact p.Prime]

theorem oneStepClusters_holds₂_atEveryPrime : StepZeroStatementAtEveryPrime p := Mult.step0_main_atEveryPrime p (w71_Ex_atEveryPrime p) (gaussFieldIsometricEmbeddings_holds₂ p)

end AbsoluteGrothendieck.WeakMarkings.U.W80

