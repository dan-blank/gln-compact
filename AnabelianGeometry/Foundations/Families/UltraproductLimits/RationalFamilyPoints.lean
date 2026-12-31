import Mathlib
import AnabelianGeometry.Foundations.Families.UltraproductLimits.RationalFamily
import AnabelianGeometry.Foundations.Curves.ProjectiveLinePlaces.PlaceOfPointInjective
import AnabelianGeometry.Foundations.Curves.SmallPoints.Existence

noncomputable section

namespace PadicSections
namespace G
namespace FamilyPointExtension

open B FrattiniFrame HR ProjectiveLineFamily PointPlaceInjectivity

variable {p l n : ℕ} {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* HE.GK K}

theorem ptEx {k' : Type} [Field k'] (x : Option k') : ∃ V : HPlace k' (RatFunc k'), OverPt x V :=
  exists_place_over_point k' x

end FamilyPointExtension
end G
end PadicSections
