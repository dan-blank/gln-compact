import AnabelianGeometry.Foundations.Statements.Tripod.SmallImage
import AnabelianGeometry.Foundations.FundamentalGroups.ProLTower.Clauses
import AnabelianGeometry.Foundations.Curves.WeilBound.Defs

namespace PadicSections
namespace G
namespace TripodCharacterSums

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums AffineCurveCorrespondences

noncomputable section

variable {K : Type} [Field K] (p l : ℕ) [Fact l.Prime] (θ : kF (K := K) p →*₀ EllAdicAlgClosure l) (N : ℕ) (c : Fin 3 → ℕ)
def PowerResidueCharacter (n : ℕ) (x : kF (K := K) p) : EllAdicAlgClosure l := θ x ^ ((p ^ n - 1) / N)
def Tq (n : ℕ) (y : kF (K := K) p) : EllAdicAlgClosure l := -∑ᶠ z ∈ {z : kF (K := K) p | z ^ p ^ n = z}, PowerResidueCharacter p l θ N n (z ^ c 0 * (z - 1) ^ c 1 * (z - y) ^ c 2)
def TripodPointsAtLevel (n : ℕ) : Set (kF (K := K) p) := {y | y ^ p ^ n = y ∧ y ≠ 0 ∧ y ≠ 1}
def JacobiSumAtLevel (u v n : ℕ) : EllAdicAlgClosure l := ∑ᶠ y ∈ TripodPointsAtLevel (K := K) p n, PowerResidueCharacter p l θ N n (y ^ u * (1 - y) ^ v)
def TraceTwistedJacobiSum (u v n : ℕ) : EllAdicAlgClosure l := ∑ᶠ y ∈ TripodPointsAtLevel (K := K) p n, PowerResidueCharacter p l θ N n (y ^ u * (1 - y) ^ v) * Tq p l θ N c n y
def AreRootsOfTwistedJacobiSums (a u v : ℕ) (x x' : EllAdicAlgClosure l) : Prop := ∀ n : ℕ, 1 ≤ n → TraceTwistedJacobiSum p l θ N c u v (a * n) = -(x ^ n + x' ^ n)
def IsRootOfUnityElement (x : EllAdicAlgClosure l) : Prop := ∃ m : ℕ, 1 ≤ m ∧ x ^ m = 1
def IsPureOfWeight₄ (a w : ℕ) (x : EllAdicAlgClosure l) : Prop := ∀ σ : EllAdicAlgClosure l →+* ℂ, ‖σ x‖ ^ 2 = ((p : ℝ) ^ a) ^ w
def IsChosenExponentTriple : Prop := ∃ s : ℤ, (N : ℤ) ∣ (c 0 : ℤ) - p ^ 4 * s ∧ (N : ℤ) ∣ (c 1 : ℤ) + s ∧ (N : ℤ) ∣ (c 2 : ℤ) - p ^ 2 * (1 - p ^ 2) * s ∧ ∀ k : ℤ, k ≠ 0 → |k| ≤ 4 * p ^ 4 → ¬ (N : ℤ) ∣ k * s
def ForallCharacterLevelData (P : ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (_ : kF (K := K) p →*₀ EllAdicAlgClosure l) (_ _ : ℕ), Prop) : Prop :=
  ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (θ : kF (K := K) p →*₀ EllAdicAlgClosure l) (a b : ℕ), Function.Injective θ → 1 ≤ a → l ^ b ∣ p ^ a - 1 → P p l K θ (l ^ b) a
def G0 (a : ℕ) : EllAdicAlgClosure l := JacobiSumAtLevel p l θ N (c 1) (c 0 + c 2) a
def M1 : Prop := ForallCharacterLevelData fun p l _ _ _ _ _ θ N a => ∀ c, IsChosenExponentTriple p N c → (∀ u v : ℕ, u = 0 ∨ v = 0 → ∃ x x', AreRootsOfTwistedJacobiSums p l θ N c a u v x x' ∧ IsPureOfWeight₄ p l a 1 x ∧ (IsPureOfWeight₄ p l a 1 x' ∨ IsPureOfWeight₄ p l a 2 x')) ∧
  ∀ h h' : ℕ, N ∣ 2 * h → N ∣ 2 * h' → ¬ (N ∣ h ∧ N ∣ h') → ∃ v x₁ x₂ x₃ x₄, AreRootsOfTwistedJacobiSums p l θ N c a 0 v x₁ x₂ ∧ AreRootsOfTwistedJacobiSums p l θ N c a h (v + h') x₃ x₄ ∧ IsPureOfWeight₄ p l a 1 x₁ ∧ IsPureOfWeight₄ p l a 1 x₂ ∧ IsPureOfWeight₄ p l a 1 x₃ ∧ IsPureOfWeight₄ p l a 2 x₄
def M2 : Prop := ForallCharacterLevelData fun p l _ _ _ _ _ θ N a => ∀ c u x, IsChosenExponentTriple p N c → IsPureOfWeight₄ p l a 1 x → (∀ v x₁ x₂, AreRootsOfTwistedJacobiSums p l θ N c a u v x₁ x₂ → x = x₁ ∨ x = x₂) → IsRootOfUnityElement l (x / G0 p l θ N c a)
end

end TripodCharacterSums
end G
end PadicSections
