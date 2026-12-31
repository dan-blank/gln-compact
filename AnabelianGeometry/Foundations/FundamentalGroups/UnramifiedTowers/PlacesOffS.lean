import Mathlib
import AnabelianGeometry.Foundations.Curves.TowerPoints.ResiduePoints

noncomputable section

namespace PadicSections
namespace G
namespace UnramifiedTowerFamily

open TwoAdicTowerPoints B HR GenusZeroSpecialisation Fin0

def Off {K : Type} [Field K] (S : Set (ValuationSubring K)) (u : ValuationSubring (HE.Cl K)) : Prop :=
  u ≠ ⊤ ∧ HE.below u ∉ S

def IsUnramifiedQuadraticCharacter {K : Type} [Field K] (S : Set (ValuationSubring K)) (W : Subgroup (HE.GK K)) (ψ : W →* ℤˣ) :
    Prop :=
  IsOpen (ψ.ker : Set W) ∧ ∀ (i : W) (u : ValuationSubring (HE.Cl K)), Off S u → HE.InertAt i.1 u →
    ψ i = 1

def IsDegreeOneFrobeniusOffS₂ {K : Type} [Field K] (S : Set (ValuationSubring K)) (p : ℕ) (g : HE.GK K) : Prop :=
  ∃ u : ValuationSubring (HE.Cl K), Off S u ∧ HE.Fr p g u 1

def IsSquareRootCharacter {K : Type} [Field K] (W : Subgroup (HE.GK K)) (e : ℤ) (ψ : W →* ℤˣ) : Prop :=
  ∀ δ : HE.Cl K, δ ^ 2 = (e : HE.Cl K) → ∀ g : W, g.1 δ = ((ψ g : ℤ) : HE.Cl K) * δ

def FrobeniusSignCondition {K : Type} [Field K] (S : Set (ValuationSubring K)) (W : Subgroup (HE.GK K)) (p : ℕ) (e : ℤ) :
    Prop :=
  (∃ g ∈ W, IsDegreeOneFrobeniusOffS₂ S p g) ∧ ∀ ψ : W →* ℤˣ, IsUnramifiedQuadraticCharacter S W ψ → (∀ g : W, IsDegreeOneFrobeniusOffS₂ S p g.1 → ψ g = 1) →
    ψ = 1 ∨ IsSquareRootCharacter W e ψ

def NegOneNotSumTwoSquaresInFixedField {K : Type} [Field K] (W : Subgroup (HE.GK K)) : Prop :=
  ∀ a b : HE.Cl K, (∀ g ∈ W, g a = a ∧ g b = b) → a ^ 2 + b ^ 2 ≠ -1

def FrobeniusSeventeenInQuadraticKernels {K : Type} [Field K] (S : Set (ValuationSubring K)) (W : Subgroup (HE.GK K)) : Prop :=
  ∃ g : W, IsDegreeOneFrobeniusOffS₂ S 17 g.1 ∧ ∀ ψ : W →* ℤˣ, IsUnramifiedQuadraticCharacter S W ψ → ψ g = 1

def SmallPrimeHypotheses {K : Type} [Field K] (S : Set (ValuationSubring K)) (W : Subgroup (HE.GK K)) : Prop :=
  FrobeniusSignCondition S W 3 (-2) ∧ FrobeniusSignCondition S W 5 (-1) ∧ (NegOneNotSumTwoSquaresInFixedField W ∨ FrobeniusSeventeenInQuadraticKernels S W)

def IsUnitSquareModThreeAndFive (d : ℤ) : Prop := d % 3 = 1 ∧ (d % 5 = 1 ∨ d % 5 = 4)

def D2 (d : ℤ) : Prop :=
  IsUnitSquareModThreeAndFive d ∧ ∃ q : ℕ, q.Prime ∧ q % 8 = 7 ∧ (d = q ∨ d = 2 * q ∨ d = -q)

def M2 : Prop := ∀ (d : ℤ) (δ : HE.Cl ℚ) (W : Subgroup (HE.GK ℚ)), D2 d → δ ^ 2 = (d : HE.Cl ℚ) →
  (∀ g, g ∈ W ↔ g δ = δ) → SmallPrimeHypotheses S₂ W

end UnramifiedTowerFamily
end G
end PadicSections
