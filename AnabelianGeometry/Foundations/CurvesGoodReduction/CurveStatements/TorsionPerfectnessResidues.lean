import Mathlib
import AnabelianGeometry.Foundations.CurvesGoodReduction.WeilPairing.PrimeLevelPerfectness
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.TateModule
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.ArithmeticStage.PrimitiveModuleWeilPairing

namespace PadicSections
namespace V

open B Matrix

def IsCharZeroOrAlgOverFinite (k : Type) [Field k] : Prop := CharZero k ∨ IsAlgebraicOverFiniteField k

def Pic0DivisibleCharZeroOrAlgOverFinite : Prop := ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsCharZeroOrAlgOverFinite k → IsFunField k F → ∀ N : ℕ, 1 ≤ N → (N : k) ≠ 0 →
    ∀ x : PicardZero k F, ∃ y : PicardZero k F, N • y = x

def PicTorsionFiniteCharZeroOrAlgOverFinite : Prop := ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsCharZeroOrAlgOverFinite k → IsFunField k F → ∀ N : ℕ, 1 ≤ N → (N : k) ≠ 0 → Finite (Pic0Tors k F N)

def PairingPerfectCharZeroOrAlgOverFinite : Prop := ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsCharZeroOrAlgOverFinite k → IsFunField k F → ∀ N : ℕ, 1 ≤ N → (N : k) ≠ 0 → ∀ e : PicardZero k F → PicardZero k F → k,
    IsWeilPairingOfLevel N e → ∀ x : PicardZero k F, N • x = 0 → x ≠ 0 → ∃ y : PicardZero k F, N • y = 0 ∧ e x y ≠ 1

def ResidueTheoremSum : Prop := ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsFunField k F → ∀ r : HPlace k F → KaehlerDifferential k F →ₗ[k] k, (∀ V, IsResidueMapAt V (r V)) →
    ∀ ω : KaehlerDifferential k F, {V | r V ω ≠ 0}.Finite ∧ ∑ᶠ V : HPlace k F, r V ω = 0

def PairingPerfectCharZeroOrAlgFiniteOfPrime : Prop :=
  CurveBasicProperties.{0} → WeilPairingPerfectPrimeLevel → Pic0DivisibleCharZeroOrAlgOverFinite → DivisorMovingLemma₂.{0} → WeilPairingExists₂.{0} → WeilPairingLevelCompat.{0} → PairingPerfectCharZeroOrAlgOverFinite

end V
end PadicSections
