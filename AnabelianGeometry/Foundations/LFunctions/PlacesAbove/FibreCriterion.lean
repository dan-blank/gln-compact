import Mathlib
import AnabelianGeometry.Foundations.LFunctions.PlacesAbove.Transitivity
import AnabelianGeometry.Foundations.Valuations.DecompositionGroup.ResidueFieldImage
import AnabelianGeometry.Foundations.Valuations.DecompositionGroup.KrullConvergence
import AnabelianGeometry.Foundations.Valuations.DecompositionGroup.FiniteResidueField
import AnabelianGeometry.Foundations.FundamentalGroups.OuterActionFactoring.FixedFieldFixing

noncomputable section

namespace PadicSections
namespace G
namespace PlaceFibreFixedField

open GaloisActionOnPlaces₄

variable {K : Type} [Field K]

theorem act_one (u : ValuationSubring (HE.Cl K)) : HE.act (1 : HE.GK K) u = u := by
  ext z; simp only [HE.act, ValuationSubring.mem_comap]; exact Iff.rfl

end PlaceFibreFixedField
end G
end PadicSections
