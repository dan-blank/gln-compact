import AnabelianGeometry.ReciprocityLaw.Local.TowerGaloisGroup
import AnabelianGeometry.ReciprocityLaw.Local.Cusps


namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Local

theorem curveAscends (p : ℕ) [Fact p.Prime] : CurveAscends p :=
  Ascent.curveAscends_of (cuspsOfPresentation p)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Local
