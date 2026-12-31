import Mathlib
import AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.Basic
import AnabelianGeometry.Foundations.Statements.MarkedCurves.FamilyData
import AnabelianGeometry.Foundations.Families.UltraproductLimits.Isomorphism

noncomputable section

namespace PadicSections
namespace G
namespace ProjectiveLineFamily

open B FrattiniFrame HR

variable {k' : Type} [Field k']

def placeOverPoint (x : Option k') (h : ∃ V : HPlace k' (RatFunc k'), OverPt x V) : HPlace k' (RatFunc k') :=
  h.choose

variable {p l n : ℕ} {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* HE.GK K}

variable (F : MarkedFamilyData p l n π) (m b : ℕ)

end ProjectiveLineFamily
end G
end PadicSections
