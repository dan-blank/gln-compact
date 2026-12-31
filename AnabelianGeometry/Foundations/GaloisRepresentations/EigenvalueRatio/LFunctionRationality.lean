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

open Classical in
def trF {n : ℕ} (R : HE.GK K →* Matrix.GeneralLinearGroup (Fin n) E) (s : ValuationSubring K) (k : ℕ) : E :=
  if h : ∃ w : ValuationSubring (HE.Cl K), w ≠ ⊤ ∧ HE.below w = s ∧ ∃ g, HE.FrobAt g w then
    Matrix.trace ((R (Classical.choose (Classical.choose_spec h).2.2)⁻¹ : Matrix (Fin n) (Fin n) E) ^ k)
  else 0

end EigenvalueRatioUnit
end G
end PadicSections
