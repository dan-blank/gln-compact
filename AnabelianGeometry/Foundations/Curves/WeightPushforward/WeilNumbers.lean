import Mathlib
import AnabelianGeometry.Foundations.Statements.MarkedCurves.GroupRingFunctions

noncomputable section

namespace PadicSections
namespace G
namespace CcGEightK

open HR Polynomial

def emb : Qb →+* ℂ :=
  haveI : Algebra.IsAlgebraic ℚ Qb := AlgebraicClosure.isAlgebraic ℚ
  (IsAlgClosed.lift (M := ℂ) (R := ℚ) (S := Qb)).toRingHom

end CcGEightK
end G
end PadicSections

end
