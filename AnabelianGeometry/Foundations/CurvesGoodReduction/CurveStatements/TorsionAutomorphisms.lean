import Mathlib
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.Defs
import AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.PicardTorsion

universe u

namespace PadicSections
namespace V

open B

def IsAlgebraicOverRat (k : Type u) [Field k] : Prop :=
  CharZero k ∧ ∀ x : k, ∃ n : ℕ, 0 < n ∧ IsIntegral ℤ ((n : k) * x)

def IsAlgebraicOverFiniteField (k : Type u) [Field k] : Prop := ∀ x : k, IsIntegral ℤ x

def IsAlgebraicOverPrimeField (k : Type u) [Field k] : Prop := IsAlgebraicOverRat k ∨ IsAlgebraicOverFiniteField k

end V
end PadicSections
