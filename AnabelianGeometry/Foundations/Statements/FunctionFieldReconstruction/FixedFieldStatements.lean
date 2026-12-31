import Mathlib
import AnabelianGeometry.Foundations.Statements.TraceWeights.PointCoordinates
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.ProSigmaTower
import AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusUniqueness.LimitAlongPlaces
import AnabelianGeometry.Foundations.Curves.WeilBound.Defs

noncomputable section

namespace PadicSections
namespace G
namespace TwoAdicTraceWeights

open TwoAdicTowerPoints UnramifiedTowerFamily B HR GenusZeroSpecialisation Fin0
open Classical

def IsOpenContainingConjugations (W : Subgroup (HE.GK ℚ)) : Prop := IsOpen (W : Set (HE.GK ℚ)) ∧ ∀ c, IsComplexConjugation₇ c → c ∈ W

end TwoAdicTraceWeights
end G
end PadicSections
