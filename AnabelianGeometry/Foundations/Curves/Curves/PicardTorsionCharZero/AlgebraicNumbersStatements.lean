import Mathlib
import AnabelianGeometry.Foundations.Curves.Curves.PicardTorsion.CharacteristicZero
import AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.ComparisonOfDefinitions
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionAutomorphisms
import AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.RiemannRoch

namespace PadicSections
namespace K

def DivisibleGroupTorsionCard : Prop := ∀ (A : Type) [AddCommGroup A] (T : ℕ → AddSubgroup A) (e : ℕ),
  (∀ (n : ℕ) (x : A), x ∈ T n ↔ n • x = 0) → (∀ n : ℕ, 1 ≤ n → ∀ x : A, ∃ y : A, n • y = x) →
  (∀ p : ℕ, p.Prime → Finite (T p) ∧ Nat.card (T p) = p ^ e) →
  ∀ N : ℕ, 1 ≤ N → Finite (T N) ∧ Nat.card (T N) = N ^ e

def PicZeroPrimeTorsionUpperBound : Prop := ∀ (k F : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field F]
  [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F]
  [IsScalarTower k (RatFunc k) F], B.IsFunField k F → ∀ p : ℕ, p.Prime →
    Nat.card (B.Pic0Tors k F p) ≤ p ^ (2 * AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.gen k F)

def PicZeroPrimeTorsionLowerBound : Prop := ∀ (k F : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field F]
  [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F]
  [IsScalarTower k (RatFunc k) F], B.IsFunField k F → Cardinal.mk k ≤ Cardinal.continuum →
    ∀ p : ℕ, p.Prime → p ^ (2 * AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.gen k F) ≤ Nat.card (B.Pic0Tors k F p)

end K
end PadicSections
