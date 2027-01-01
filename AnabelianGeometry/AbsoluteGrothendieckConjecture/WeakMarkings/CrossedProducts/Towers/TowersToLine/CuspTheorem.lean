import AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Basic
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.BranchPointExistence
import AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.GaussFields.GaussPointClasses
import AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.TowersToLine.LatticeAlgebraicityScaling
import AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.TowersToLine.CuspConjugation


namespace AbsoluteGrothendieck.WeakMarkings.U.W77
variable {p : ℕ} [Fact p.Prime]

theorem cuspCondition_of_inputs (hI : In p) : CuspCondition p :=
  Tw.tw_Cusp hI

end AbsoluteGrothendieck.WeakMarkings.U.W77
