import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SurfaceRelation.Linearisation
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.PowerSeries.Evaluation
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CupProduct.BallQuotientTorsion
import AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part05
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CupProduct.Properties
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.IntegralFamilies.SeriesLinearity
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Arcs.GoodChart
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Deformations.HenselCorrection
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Deformations.Thickening
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Arcs.Arcs
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Deformations.BlockFamily
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Deformations.DeterminantDerivative
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Deformations.IdealDescent
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Deformations.BorderedRegularity
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CupProduct.ProductDecomposition
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Derivations.RationalRelations
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.PowerSeries.TensorProduct
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Derivations.TraceCompatibility
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.PowerSeries.PartialCoefficients
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Derivations.OperatorExistence

namespace ProPGrothendieck.SurfaceGroupOuterActions
theorem ld_of_an_of_rp : LogarithmConvergenceBounds → FamiliesDerivationsFromGenerators → FamilyLeadingTerms := fun an rp => B.ld an rp B.lk B.ck (B.gc an rp B.lk B.ck)
theorem repDeformation_id : LogarithmConvergenceBounds → FamiliesDerivationsFromGenerators → IntegralFamilyIdentityPrinciple := fun an rp => B.id_of an rp B.ek B.lk B.ck (B.gc an rp B.lk B.ck)
theorem ar_of_rp_of_co_of_ld : FamiliesDerivationsFromGenerators → GoodPointsDenseInCone → FamilyLeadingTerms → RankAtLeastThreeRepresentation := fun rp co ld => B.ar rp co ld B.ek B.lk (B.hr B.lk)
theorem familyThickening_of : FamiliesDerivationsFromGenerators → FamilyThickening := fun rp => B.th rp B.ek B.lk (B.hr B.lk)
theorem yf_of_rp : FamiliesDerivationsFromGenerators → TriangularFamily := fun rp => B.yf rp B.ek B.lk
theorem unboundedOrbitRank_of_triangularFamily : LogarithmConvergenceBounds → WordsAreLogarithmCombinations → FamiliesDerivationsFromGenerators → RankAtLeastThreeRepresentation → IntegralFamilyIdentityPrinciple → FamilyThickening → TriangularFamily → UnboundedOrbitRank := fun an li rp ar id th yf => B.go an li rp ar id th yf B.ek (B.dc an)
end ProPGrothendieck.SurfaceGroupOuterActions
