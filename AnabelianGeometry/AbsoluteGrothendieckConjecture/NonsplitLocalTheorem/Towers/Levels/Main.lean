import AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Notation
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.GaussFields.GaussPointClasses
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.Levels.LatticeScaling
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.Levels.CuspConjugation


namespace AbsoluteGrothendieck.CrossedProductExtension.W77
variable {p : ℕ} [Fact p.Prime]

theorem cuspCondition_of_inputs₂ (hI : In p) : CuspCondition p :=
  Tw.tw_Cusp hI

end AbsoluteGrothendieck.CrossedProductExtension.W77
