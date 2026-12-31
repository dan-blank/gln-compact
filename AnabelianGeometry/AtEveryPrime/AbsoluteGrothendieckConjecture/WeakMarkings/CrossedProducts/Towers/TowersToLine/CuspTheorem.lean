import AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.TowersToLine.CuspTheorem
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.TowersToLine.CuspConjugation


namespace AbsoluteGrothendieck.WeakMarkings.U.W77
variable {p : ℕ} [Fact p.Prime]

theorem cuspCondition_of_inputs_atEveryPrime (hI : InAtEveryPrime p) : CuspConditionAtEveryPrime p :=
  Tw.tw_Cusp_atEveryPrime hI

end AbsoluteGrothendieck.WeakMarkings.U.W77

