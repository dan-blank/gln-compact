import Mathlib
import AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.DivisorClasses
import AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.PicardTorsion

universe u

namespace PadicSections
namespace V

open B

def IsAlgebraicOverRat (k : Type u) [Field k] : Prop :=
  CharZero k ∧ ∀ x : k, ∃ n : ℕ, 0 < n ∧ IsIntegral ℤ ((n : k) * x)

def IsAlgebraicOverFiniteField (k : Type u) [Field k] : Prop := ∀ x : k, IsIntegral ℤ x

def IsAlgebraicOverPrimeField (k : Type u) [Field k] : Prop := IsAlgebraicOverRat k ∨ IsAlgebraicOverFiniteField k

def PicTorsionCardOverPrimeClosure : Prop := ∀ (k F : Type u) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsAlgebraicOverPrimeField k → IsFunField k F → ∀ g : ℕ, IsGenus k F g → ∀ N : ℕ, 1 ≤ N → (N : k) ≠ 0 →
    Finite (Pic0Tors k F N) ∧ Nat.card (Pic0Tors k F N) = N ^ (2 * g)

end V
end PadicSections
