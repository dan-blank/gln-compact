import AnabelianGeometry.Foundations.Curves.FunctionFieldData.Defs

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace NilpotenceDefinitions

open FrobeniusLevelData

variable (X : FrobeniusLevelData)

def R0 (La : Finset X.A) : Submodule X.Wk X.A :=
  Submodule.span X.Wk {z | ∃ (j : ℕ) (l : X.A), l ∈ La ∧ z = X.Dt.y ^ j * l}

def ThetaIterateSpan (n0 : ℕ) (x0 : Fin X.t → ℕ) (D : Polynomial X.Wk) (La : Finset X.A) : Submodule X.Wk X.A :=
  Submodule.span X.Wk {z | ∃ (N j : ℕ) (l : X.A), l ∈ La ∧
    z = (X.ThetaOperator₂ n0 x0 0)^[N] (X.EvalAtCoordinate D * X.Dt.y ^ j * l)}

def IsIntegralLiftChoice (La : Finset X.A) (S : X.A) : Prop :=
  (1 : X.A) ∈ R0 X La ∧ (∀ a ∈ R0 X La, ∀ b ∈ R0 X La, a * b ∈ R0 X La) ∧
  (∃ s ∈ R0 X La, S = s ^ (X.q ^ (X.κ - 1))) ∧
  X.red '' (R0 X La : Set X.A) =
    ((integralClosure (Algebra.adjoin X.k {X.red X.Dt.y}) X.K : Subalgebra _ X.K) : Set X.K) ∧
  X.red S ≠ 0 ∧
  (∀ v : ValuationSubring X.K, v ≠ ⊤ → X.red X.Dt.y ∈ v →
    (v.valuation (X.red S) < 1 ↔ X.Cusp v)) ∧
  (∃ m : ℕ, ∃ z ∈ R0 X La, S ^ m = X.Dt.y * z) ∧
  (∀ i, ∃ m : ℕ, S ^ m * X.H i ∈ R0 X La ∧
    S ^ m * (((X.h i)⁻¹ : X.Aˣ) : X.A) ^ (X.q ^ (X.κ - 1)) ∈ R0 X La) ∧
  IsUnit S ∧ ∀ a : X.A, ∃ m : ℕ, (X.Dt.y * X.EvalAtCoordinate X.D0) ^ m * a ∈ R0 X La

end NilpotenceDefinitions
end Hzk
end G
end PadicSections
