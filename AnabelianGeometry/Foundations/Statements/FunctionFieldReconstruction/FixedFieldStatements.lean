import Mathlib
import AnabelianGeometry.Foundations.Statements.TraceWeights.CuspEigenvalue
import AnabelianGeometry.Foundations.Statements.ModTwoSections.Part02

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
