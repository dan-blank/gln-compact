import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.ProSigmaLevels.PermutationStatement
import AnabelianGeometry.Foundations.FundamentalGroups.FiniteSupport.SheafStatement
import AnabelianGeometry.Foundations.Statements.Sections.GenusZero
import AnabelianGeometry.Foundations.Curves.CubicCover.GaloisAction
import AnabelianGeometry.Foundations.Curves.ProjectiveLinePlaces.CoefficientTransport
import AnabelianGeometry.Foundations.Curves.ProjectiveLinePlaces.PlacesOverPoints
import AnabelianGeometry.Foundations.Curves.SmallPoints.Existence
import AnabelianGeometry.Foundations.Curves.SmallPoints.Uniqueness
import AnabelianGeometry.Foundations.FundamentalGroups.AddingPlace.PlaceTranslate
import AnabelianGeometry.Foundations.FundamentalGroups.TowerMatching.ConstantField

noncomputable section

namespace PadicSections
namespace G
namespace SecGcInstI0

open B HR HR.RatFuncPlaceTransport

namespace P

open B HR HR.RatFuncPlaceTransport

variable {K : Type} [Field K]

theorem charP_cl (p : ℕ) (ka : Type) [Field ka] [CharP ka p] [Algebra ka K] : CharP (HE.Cl K) p :=
  charP_of_injective_ringHom (f := (algebraMap K (HE.Cl K)).comp (algebraMap ka K))
    ((algebraMap K (HE.Cl K)).comp (algebraMap ka K)).injective p

end P

end SecGcInstI0
end G
end PadicSections
