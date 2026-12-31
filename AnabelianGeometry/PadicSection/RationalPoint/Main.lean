import AnabelianGeometry.PadicSection.RationalPoint.Configuration
import AnabelianGeometry.PadicSection.RationalPoint.Constants
import AnabelianGeometry.PadicSection.RationalPoint.CuspImage
import AnabelianGeometry.PadicSection.RationalPoint.Injectivity
import AnabelianGeometry.PadicSection.RationalPoint.ExistenceUniqueness
import AnabelianGeometry.PadicSection.RationalPoint.NoNode
import AnabelianGeometry.PadicSection.RationalPoint.TameLimit
import AnabelianGeometry.PadicSection.RationalPoint.Tower


namespace MainClauses.AnabelianReciprocity.PadicSection
open Point

theorem pointStep : PointStep :=
  pointStep_of
    (proPExistence_of (fun _ _ => nonempty_constants) configurationStep tameLimitStep noNodeStep
      cuspImageStep)
    (proPUniqueness_of (fun _ _ => nonempty_constants) configurationStep injectivityStep)

end MainClauses.AnabelianReciprocity.PadicSection
