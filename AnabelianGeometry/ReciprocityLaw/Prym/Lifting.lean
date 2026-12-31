import AnabelianGeometry.ReciprocityLaw.Prym.LiftingDimensions
import AnabelianGeometry.ReciprocityLaw.Prym.LiftingKummer
import AnabelianGeometry.ReciprocityLaw.Prym.LiftingLattices
import AnabelianGeometry.ReciprocityLaw.Prym.LiftingScalars
import AnabelianGeometry.ReciprocityLaw.Prym.LiftingTate


namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym
open Lifting

theorem cyclicRigidity : CyclicRigidity :=
  cyclicRigidity_of_cohomology (cohomologyRigidity (tateRigidity dimensionCount latticesExist))

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym
