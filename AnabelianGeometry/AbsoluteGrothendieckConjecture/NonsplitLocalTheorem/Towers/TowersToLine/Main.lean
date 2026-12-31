import AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Notation
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.GaussFields.GaussPointClasses
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowersToLine.CuspCentralisers
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowersToLine.FormPullback
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowersToLine.ImageDerivation
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowersToLine.PullbackConclusion
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowersToLine.OpenStabiliserGenerators
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowersToLine.WeightOneForm


namespace AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints
open AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers

variable (p : ℕ) [Fact p.Prime]

theorem perfectnessStatement_holds₄ (h : In p) : PerfectnessStatement p := CU.perfectnessStatement_of_In p h
theorem algebraicFormsSpan_holds₁₀ (h : In p) : AlgebraicFormsSpan p := CU.algebraicFormsSpan_of_In p h
theorem twistedConjugationAction_holds₇ (h : In p) : TowerFormsPoints.TwistedConjugationAction p := PT.pt_Tw p h
theorem generatorsOpenStabiliser_holds₅ (h : In p) : GeneratorsOpenStabiliser p := PT.pt_Gens p h
theorem hyperplanePointGivesClass_holds₅ (h : In p) : HyperplanePointGivesBlock p := KY.hyperplanePointGivesClass_of_span_of_generators h (algebraicFormsSpan_holds₁₀ p h) (generatorsOpenStabiliser_holds₅ p h)

end AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints
