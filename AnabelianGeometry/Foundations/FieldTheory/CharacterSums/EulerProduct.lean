import Mathlib
import AnabelianGeometry.Foundations.FieldTheory.CharacterSums.Defs

noncomputable section

open Polynomial

namespace PadicSections
namespace G
namespace MonicPolyFactorBijection

variable {F : Type} [Field F]

def Phi (D : MonicIrreduciblePoly F →₀ ℕ) : F[X] := D.prod fun P e => P.1 ^ e

end MonicPolyFactorBijection

end G
end PadicSections
