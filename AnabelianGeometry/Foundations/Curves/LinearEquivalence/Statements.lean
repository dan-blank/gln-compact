import Mathlib
import AnabelianGeometry.Foundations.Curves.LinearEquivalence.Defs

namespace PadicSections
namespace G

open B

def OrdinarityCriterion : Prop :=
  ∀ (l : ℕ), l.Prime → l ≠ 2 → ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
    IsFunField k F → ∀ BB : HDiv k F, IsHalfCanonicalDivisor BB → ∀ (N : DisjointReducedDivisorNormalForm l k F) (D : HDiv k F),
      (∃ f : F, f ≠ 0 ∧ IsDivOf k F f (N.sum + (l : ℤ) • D)) →
      (IsNewPartOrdinary l BB (N.sum + (l : ℤ) • D) ↔ ∀ j : ℕ, 1 ≤ j → 2 * j < l → ¬ HasNonzeroRiemannRochSpace BB (N.M D j))

def PrincipalDivisorDegreeZeroAlgClosed : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F], IsFunField k F →
    ∀ D ∈ Prin k F, D.deg = 0

end G
end PadicSections
