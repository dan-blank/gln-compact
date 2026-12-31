import AnabelianGeometry.SectionConjecture.Places.Basic
import AnabelianGeometry.SectionConjecture.Places.Bertini
import AnabelianGeometry.SectionConjecture.GaussValuation.Extensions
import AnabelianGeometry.SectionConjecture.GenusInequality.SpecialisationOfPlaces
import AnabelianGeometry.SectionConjecture.Specialisation.Unramified
import AnabelianGeometry.SectionConjecture.Specialisation.OneBranchPoint
import AnabelianGeometry.SectionConjecture.Specialisation.InfiniteExtensions
import AnabelianGeometry.SectionConjecture.ConstantExtensions.ExtensionOfPlaces
import AnabelianGeometry.SectionConjecture.GoodReduction.AlmostAllValuations
import AnabelianGeometry.SectionConjecture.UnramifiedOutsideS.MaximalUnramified
import AnabelianGeometry.SectionConjecture.FundamentalGroups.HopfProperty
import AnabelianGeometry.SectionConjecture.FundamentalGroups.ChangeOfConstants
import AnabelianGeometry.SectionConjecture.FundamentalGroups.CuspsAndCentre
import AnabelianGeometry.SectionConjecture.MovingPointSpecialisation.Main
import AnabelianGeometry.SectionConjecture.Hurwitz.Main
import AnabelianGeometry.PadicSection.Defs


noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Convolution
open SectionsAndComplements.FunctionField₂ Curve
open scoped Pointwise IntermediateField

class CurveTheory : Prop where
  riemannRoch : RiemannRochStatement
  canonical : Canon
  riemannExistence : RiemannExistenceStatement

namespace CurveTheory
variable [CurveTheory]

theorem places : Basics := basics riemannRoch

theorem hurwitz : Hurwitz := hurwitz_of_canon riemannRoch places canonical

theorem genusInequality : I1 := i1 riemannRoch places i0

theorem reductionOfCovers : R3 :=
  specialisation_infinite_of_finite places (r2 riemannRoch hurwitz places (bertini riemannRoch) i0 genusInequality
    (UnramifiedSpecialisation.r1 riemannRoch hurwitz places i0 genusInequality))

theorem goodReduction : G := AlmostAllGoodReduction.good_reduction_almost_all_valuations riemannRoch places i0 genusInequality constExt

theorem changeOfConstants : B := change_of_constants_bijective riemannExistence profinite_surface_group_properties maximal_unramified_outside_properties constExt goodReduction riemannRoch

theorem surfaceGroups : M := SurfaceGroups₃.nonabelian_centreFree_cusps_of_riemannExistence riemannExistence profinite_surface_group_properties maximal_unramified_outside_properties constExt riemannRoch places

theorem specialisation : GrothendieckSpecialisation :=
  sp riemannRoch reductionOfCovers goodReduction changeOfConstants riemannExistence profinite_surface_group_properties maximal_unramified_outside_properties constExt
    genusInequality

end CurveTheory

end MainClauses.AnabelianReciprocity.PadicSection.Convolution
