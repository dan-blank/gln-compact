import AnabelianGeometry.ProPReciprocityLaw.Motives.DeRhamCurves
import AnabelianGeometry.ProPReciprocityLaw.Motives.LevelCurves


namespace MainClauses.AnabelianReciprocity.ProP.Motives
open AnabelianReciprocityLaw.DeRham

variable {p : ℕ} [Fact p.Prime] {B : DeRhamRing p} (hp : p ≠ 2) (tate : AxSenTate p)
  (approximation : Approximation) (homology : HomologyIsSum) (constituents : ConstituentsAreDeRham B)
include hp tate approximation homology constituents

theorem levelsAreDeRham : LevelsAreDeRham B := fun N τ h =>
  isDeRham_of_isCurveRep hp tate approximation homology constituents (levelsAreCurves p N τ h)

end MainClauses.AnabelianReciprocity.ProP.Motives
