import AnabelianGeometry.Foundations.Curves.AffineCurves.Defs
import AnabelianGeometry.Foundations.Curves.GoodReduction.AlmostEverywhere
import AnabelianGeometry.Foundations.FundamentalGroups.Sections.FourPuncturedLineExample
import AnabelianGeometry.Foundations.Statements.Sections.ConstantCurves
import AnabelianGeometry.Foundations.FundamentalGroups.ProSigmaModels.Conjugation
import AnabelianGeometry.Foundations.FundamentalGroups.ProSigmaModels.StrongForm
import AnabelianGeometry.Foundations.FundamentalGroups.LiftingAutomorphisms.Lemmas
import AnabelianGeometry.Foundations.Curves.ProjectiveLinePlaces.PlaceOfPointInjective
import AnabelianGeometry.Foundations.Curves.TowerReduction.ResidueMap
import AnabelianGeometry.Foundations.Curves.TowerReduction.PlacesEquivariance
import AnabelianGeometry.Foundations.Curves.GoodReduction.GaussRingExtension

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums SecGcInstI0.P HR.RatFuncPlaceTransport

variable {K : Type} [Field K]

theorem comap_valuation_lt_one_iff {F E : Type} [Field F] [Field E] (g : F →+* E) (W : ValuationSubring E) (x : F) :
    (W.comap g).valuation x < 1 ↔ W.valuation (g x) < 1 := by
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne, ValuationSubring.valuation_le_one_iff,
    ValuationSubring.valuation_le_one_iff, ValuationSubring.mem_comap, Ne, Ne, GaussRingUniqueExtension₃.val_one_comap]

end AffineCurveCorrespondences
end G
end PadicSections
