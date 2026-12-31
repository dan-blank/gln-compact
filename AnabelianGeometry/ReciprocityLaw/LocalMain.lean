import AnabelianGeometry.ReciprocityLaw.Local.Main
import AnabelianGeometry.ReciprocityLaw.Schemes.Main


namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw

theorem localLaw : LocalLaw :=
  Local.localLaw_of fun L _ _ Y => (curveIffCurveOver L Y).trans (curveOverIffModel L L Y)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
