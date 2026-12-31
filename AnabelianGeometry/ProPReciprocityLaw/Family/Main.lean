import AnabelianGeometry.ProPReciprocityLaw.Family.Boundary.Main
import AnabelianGeometry.ProPReciprocityLaw.Family.Chart.Main
import AnabelianGeometry.ProPReciprocityLaw.Family.Deformation.Main
import AnabelianGeometry.ProPReciprocityLaw.Family.Disc
import AnabelianGeometry.ProPReciprocityLaw.Family.Projection.Main
import AnabelianGeometry.ProPReciprocityLaw.Family.Tangent.Main
import AnabelianGeometry.ProPReciprocityLaw.Family.Universal.Main


namespace MainClauses.AnabelianReciprocity.ProP.Family

theorem discExists_holds : DiscExists :=
  discExists (chartExists (projectionExists tangentBound (deformationBound tangentBound)
    nullDimension (boundaryDimension nullDimension))) familyOfChart

end MainClauses.AnabelianReciprocity.ProP.Family
