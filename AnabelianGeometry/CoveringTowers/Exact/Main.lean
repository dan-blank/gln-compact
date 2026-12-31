import AnabelianGeometry.CoveringTowers.Exact.Classes.Main
import AnabelianGeometry.CoveringTowers.Exact.Twist.Limit
import AnabelianGeometry.CoveringTowers.Exact.Twist.Main


namespace MainClauses.AnabelianReciprocity.Tower

theorem normalisationTheorem : NormalisationTheorem :=
  Exact.Twist.normalisationTheorem_of fun _ _ _ _ _ _ h =>
    Exact.Twist.equalityStep h (by apply Exact.classStep)

end MainClauses.AnabelianReciprocity.Tower
