import ArtinConjecture.GaloisFields.Statements.RelativeHomology.SimplicialApproximation
import ArtinConjecture.GaloisFields.Topology.TruncationTriangulation.Main
import ArtinConjecture.GaloisFields.Topology.FanTriangulation.Main
import ArtinConjecture.GaloisFields.Topology.ComponentFans.Main
import ArtinConjecture.GaloisFields.Topology.ConeFan.Main
import ArtinConjecture.GaloisFields.Combinatorics.OrderedSubdivision.GenericOrderedFan
import ArtinConjecture.GaloisFields.Topology.ConeFan.ProperActionOnRays
import ArtinConjecture.GaloisFields.Combinatorics.OrderedSubdivision.Main
import ArtinConjecture.GaloisFields.Lattices.MahlerCriterion.CompactTruncation
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.RelativeDegree
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.RelativeCycleDegree ArtinSoluble

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem geo_of_polyhedralFan (hK : ArtinGalois.TFan.PFanRays) : ArtinGalois.SmallTriangulationOrientation.Geo :=
  ArtinGalois.NeighbourhoodTriangulation.geometryOfNeighbourhoodTriang_holds (ArtinGalois.LoewnerFineOrderedFan.triangulation_of_orderedFan_holds (ArtinGalois.FineOrderedFan.componentFan_holds
    (ArtinGalois.OpenConeFanExistence.cFanJ2_holds (ArtinGalois.OrderedFanSubdivision.oFanGenJ_holds hK ArtinGalois.OrderedFanSubdivision.ordSub_holds) ArtinGalois.OpenConeFanExistence.stabRaysProper_holds)))

end ArtinGaloisProofs.RelativeDegree
