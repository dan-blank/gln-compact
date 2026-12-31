import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.Defs
import AnabelianGeometry.Foundations.Curves.WeilBound.Defs

noncomputable section

namespace PadicSections
namespace G
namespace TwoAdicTraceWeights

open GenusZeroSpecialisation Polynomial

def aq {k : Type} [Field k] (q : ℕ) (l : k) : ℤ :=
  (q : ℤ) - (Nat.card {P : k × k // P.1 ^ q = P.1 ∧ P.2 ^ q = P.2 ∧ P.2 ^ 2 = P.1 * (P.1 - 1) * (P.1 - l)} : ℤ)

def ForAllOddPrimePlaces (X : ℕ → ValuationSubring (HE.Cl ℚ) → Prop) : Prop :=
  ∀ (p : ℕ) (u : ValuationSubring (HE.Cl ℚ)), p.Prime → p ≠ 2 → u.valuation (p : HE.Cl ℚ) < 1 → X p u

def TA : Prop := ForAllOddPrimePlaces fun p u => p % 36 = 1 → ∀ (y' : ClosureResidueField u) (Z : Set (ClosureResidueField u)) (K₀ : ℕ), y' ^ ((p - 1) / 2) = -1 →
  (∀ y ∈ Z, y ^ ((p - 1) / 2) = -1) →
  (∀ K, K₀ ≤ K → ∃ z z' : ClosureResidueField u, z ^ 2 ^ K ∈ Z ∧ z' ^ 2 ^ K = y' ∧
    aq (p ^ 2 ^ K) (z ^ 2) ^ 2 = aq (p ^ 2 ^ K) (z' ^ 2) ^ 2) → y' ∈ Z ∨ y'⁻¹ ∈ Z

def fL : ℤ[X][X] := X * (X - 1) * (X - C X)

def LegendreHassePolynomial (p : ℕ) : ℤ[X] := (fL ^ ((p - 1) / 2)).coeff (p - 1)

def LegendrePowerCoefficient (p r m a b : ℕ) : ℤ[X] := (fL ^ ((p ^ m - 1) / 2 * p ^ r) * X ^ b).coeff (p ^ m * a)

def IsHassePowerModPrime (p : ℕ) (G : ℤ[X]) : Prop := ∃ N : ℕ, (p : ℤ[X]) ∣ G - LegendreHassePolynomial p ^ N ∧ G.natDegree ≤ (p - 1) / 2 * N

def ForallOddPrimeAndExponent (X : ℕ → ℕ → Prop) : Prop := ∀ p r : ℕ, p.Prime → p ≠ 2 → X p r

def D0 : Prop := ForallOddPrimeAndExponent fun p r => ∀ m m' a b, b ≤ 3 * p ^ r / 2 →
  (p : ℤ[X]) ^ (r + 1) ∣ LegendrePowerCoefficient p r (m + m') a b -
    ∑ c ∈ Finset.range (3 * p ^ r / 2 + 1), expand ℤ (p ^ m) (LegendrePowerCoefficient p r m' a c) * LegendrePowerCoefficient p r m c b

def D1 : Prop := ForallOddPrimeAndExponent fun p r => (LegendreHassePolynomial p).coeff 0 ^ 2 = 1 ∧ (LegendreHassePolynomial p).coeff ((p - 1) / 2) ^ 2 = 1 ∧
  (LegendreHassePolynomial p).natDegree = (p - 1) / 2 ∧ ∀ m, r < m → IsHassePowerModPrime p (LegendrePowerCoefficient p r m (3 * p ^ r / 2) (p ^ r)) ∧
    ∀ a a' b b', b ≤ 3 * p ^ r / 2 → b' ≤ 3 * p ^ r / 2 →
      (p : ℤ[X]) ∣ LegendrePowerCoefficient p r m a b * LegendrePowerCoefficient p r m a' b' - LegendrePowerCoefficient p r m a b' * LegendrePowerCoefficient p r m a' b

def D2 : Prop := ForallOddPrimeAndExponent fun p r => ∃ (G G' : ℤ[X]) (m₀ : ℕ), IsHassePowerModPrime p G ∧ IsHassePowerModPrime p G' ∧
  ∀ (R : Type) [CommRing R] (L : R) (m : ℕ), (p : R) ^ (r + 1) = 0 → m₀ ≤ m → L ^ p ^ m = L →
    IsUnit (aeval L (LegendreHassePolynomial p)) →
      aeval L (∑ c ∈ Finset.range (3 * p ^ r / 2 + 1), LegendrePowerCoefficient p r m c c) *
          ∏ i ∈ Finset.range m, aeval (L ^ p ^ i) G' = ∏ i ∈ Finset.range m, aeval (L ^ p ^ i) G

def D3 : Prop := ForAllOddPrimePlaces fun p u => ∀ (r m : ℕ) (L : HE.Cl ℚ), r < m → L ^ p ^ m = L →
  u.valuation ((aq (p ^ m) (resOr u L) : HE.Cl ℚ) -
      aeval L (∑ c ∈ Finset.range (3 * p ^ r / 2 + 1), LegendrePowerCoefficient p r m c c)) ≤
    u.valuation ((p : HE.Cl ℚ) ^ (r + 1))

def IsFrobeniusUnitRoot (u : ValuationSubring (HE.Cl ℚ)) (q : ℕ) (a : ℤ) (x : HE.Cl ℚ) : Prop :=
  x ^ 2 - (a : HE.Cl ℚ) * x + (q : HE.Cl ℚ) = 0 ∧ u.valuation x = 1

def T2 : Prop := ForAllOddPrimePlaces fun p u => ∀ (m n c : ℕ) (a a' : Fin n → ℤ) (x x' : Fin n → HE.Cl ℚ), 1 ≤ m → 1 ≤ c →
  p ^ m % 8 = 1 →
  (∀ i, IsFrobeniusUnitRoot u (p ^ m) (a i) (x i) ∧ IsFrobeniusUnitRoot u (p ^ m) (a' i) (x' i) ∧ a i % 8 = 2 ∧ a' i % 8 = 2 ∧
    a i ^ 2 ≤ 4 * (p : ℤ) ^ m ∧ a' i ^ 2 ≤ 4 * (p : ℤ) ^ m) →
  (∏ i, x i) ^ c = (∏ i, x' i) ^ c → ∑ i, a i = ∑ i, a' i

def TraceSumOverRoots (u : ValuationSubring (HE.Cl ℚ)) (q e : ℕ) (Y : HE.Cl ℚ) : ℤ :=
  ∑ᶠ Z ∈ {Z : HE.Cl ℚ | Z ^ e = Y}, aq q (resOr u (Z ^ 2))

def TwoPowerExponentRelation (u : ValuationSubring (HE.Cl ℚ)) (p : ℕ) (Y Y' : HE.Cl ℚ) : Prop :=
  ∃ k M : ℕ, 2 ≤ k ∧ 1 ≤ M ∧ ∀ j e : ℕ,
    e * (p ^ 2 ^ k - 1) = 2 ^ k * ((p ^ 2 ^ k) ^ (2 * M * j + 1) - 1) →
      TraceSumOverRoots u ((p ^ 2 ^ k) ^ (2 * M * j + 1)) e Y = TraceSumOverRoots u ((p ^ 2 ^ k) ^ (2 * M * j + 1)) e Y'

def S1 : Prop := ForAllOddPrimePlaces fun p u => p % 36 = 1 → ∀ (y' : ClosureResidueField u) (Z : Set (ClosureResidueField u)) (K₀ : ℕ), y' ^ ((p - 1) / 2) = -1 →
  (∀ y ∈ Z, y ^ ((p - 1) / 2) = -1) →
  (∀ K, K₀ ≤ K → ∃ z z' : ClosureResidueField u, z ^ 2 ^ K ∈ Z ∧ z' ^ 2 ^ K = y' ∧
    aq (p ^ 2 ^ K) (z ^ 2) ^ 2 = aq (p ^ 2 ^ K) (z' ^ 2) ^ 2) →
  ∃ Y Y' : HE.Cl ℚ, Y ^ ((p - 1) / 2) = -1 ∧ Y' ^ ((p - 1) / 2) = -1 ∧ resOr u Y ∈ Z ∧ resOr u Y' = y' ∧
    TwoPowerExponentRelation u p Y Y'

def HasSmallDigits (p a : ℕ) : Prop := ∀ d ∈ Nat.digits p a, 2 * d < p

def C4 : Prop := ∀ p k a₀ a : ℕ, p.Prime → p % 36 = 1 → 2 ≤ k → a₀ * (p ^ 2 - 1) = p ^ 2 ^ k - 1 →
  2 ^ (k - 1) ∣ a → a < p ^ 2 ^ k - 1 →
  (∀ t : ℕ, t.Coprime (p ^ 2 ^ k - 1) → (HasSmallDigits p (t * a % (p ^ 2 ^ k - 1)) ↔ HasSmallDigits p (t * a₀ % (p ^ 2 ^ k - 1)))) →
    ∃ g ∈ [1, p, (p ^ 2 - 1) / 2 - 1, (p ^ 2 - 1) / 2 - p], a = g * a₀

def S3 : Prop := ForAllOddPrimePlaces fun p u => p % 36 = 1 → ∀ Y Y' : HE.Cl ℚ, Y ^ ((p - 1) / 2) = -1 → Y' ^ ((p - 1) / 2) = -1 →
  TwoPowerExponentRelation u p Y Y' → Y' = Y ∨ Y' * Y = 1

end TwoAdicTraceWeights
end G
end PadicSections
