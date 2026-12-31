import AnabelianGeometry.ReciprocityLaw.Schemes.Comparison
import AnabelianGeometry.ReciprocityLaw.Schemes.CurveOfField
import AnabelianGeometry.ReciprocityLaw.Schemes.CuspidalInertia


namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
open Schemes

theorem curveOverIffModel : Step.CurveOverIffModel :=
  curveOverIffModel_of fieldOfCurve curveOfField comparisonExists cuspidalInertiaEq

theorem curveIffCurveOver : Step.CurveIffCurveOver :=
  curveIffCurveOver_of fieldOfCurve comparisonExists

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
