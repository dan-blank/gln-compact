import AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Basic
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.BranchPointExistence
import AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.GaussFields.GaussPointClasses
import AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.TowersToLine.CuspGroupCentraliser
import AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.TowersToLine.FormPullback
import AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.TowersToLine.ImageDerivation
import AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.TowersToLine.DerivationConclusion
import AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.TowersToLine.OpenStabiliserGenerators
import AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.TowersToLine.WeightOneForm


namespace AbsoluteGrothendieck.WeakMarkings.U.TowerFormsPoints
open AbsoluteGrothendieck.WeakMarkings.U.L0 AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers

variable (p : ℕ) [Fact p.Prime]

theorem perfectnessStatement_holds₂ (h : In p) : PerfectnessStatement p := CU.perfectnessStatement_of_inputs p h
theorem algebraicFormsSpan_holds₈ (h : In p) : AlgebraicFormsSpan p := CU.algebraicFormsSpan_of_inputs p h
theorem twistedConjugationAction_holds₅ (h : In p) : TowerFormsPoints.TwistedConjugationAction p := PT.pt_Tw p h
theorem generatorsOpenStabiliser_holds₃ (h : In p) : GeneratorsOpenStabiliser p := PT.pt_Gens p h
theorem hyperplanePointGivesClass_holds₃ (h : In p) : HyperplanePointGivesBlock p := KY.hyperplanePointGivesClass_of_span₄ h (algebraicFormsSpan_holds₈ p h) (generatorsOpenStabiliser_holds₃ p h)

end AbsoluteGrothendieck.WeakMarkings.U.TowerFormsPoints
