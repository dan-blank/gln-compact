import AnabelianGeometry.ProPReciprocityLaw.Bound.Approximate.Main
import AnabelianGeometry.ProPReciprocityLaw.Bound.Cut.Main
import AnabelianGeometry.ProPReciprocityLaw.Bound.Assembly
import AnabelianGeometry.ProPReciprocityLaw.Bound.Nearby.Main
import AnabelianGeometry.ProPReciprocityLaw.Bound.Rank.Main
import AnabelianGeometry.ProPReciprocityLaw.Bound.Readings.Main
import AnabelianGeometry.ProPReciprocityLaw.Bound.Weight.Main
import AnabelianGeometry.ProPReciprocityLaw.Bound.Window.Main

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Bound

theorem periodBound : PeriodBound :=
  periodBound_of existsCut (nearbyConjugatesAgree existsPresentation sameImagesOfPresentation)
    readingsAgree rankLE

end MainClauses.AnabelianReciprocity.ProP.Bound
