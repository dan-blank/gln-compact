import Mathlib
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import AnabelianGeometry.Foundations.Statements.MarkedCurves.GroupRingFunctions

noncomputable section

open Polynomial

namespace PadicSections
namespace G
namespace EigenvalueRatioUnit

variable {K E : Type} [Field K] [Field E]

def placeDegreeLog (q : ℕ) (s : ValuationSubring K) : ℕ := Nat.log q (Nat.card (IsLocalRing.ResidueField s))

end EigenvalueRatioUnit
end G
end PadicSections
