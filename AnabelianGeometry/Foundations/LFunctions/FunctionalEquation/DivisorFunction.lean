import Mathlib
import AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.HeckeStatements

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

def hR {R : Type} [CommRing R] (a b : R) : ℕ → R
  | 0 => 1
  | 1 => a
  | n + 2 => a * hR a b (n + 1) - b * hR a b n

def laW {ka K : Type} [Field ka] [Field K] [Algebra ka K] {R : Type} [CommRing R] (sq : R)
    (yx : B.HPlace ka K → R) (E : B.HDiv ka K) : R :=
  if 0 ≤ E then
    ∏ x ∈ E.support, hR (sq ^ x.deg * yx x) ((Nat.card ka ^ x.deg : ℕ) : R) (E x).toNat
  else 0

end FunctionFieldLFunctionRoots
end G
end PadicSections
