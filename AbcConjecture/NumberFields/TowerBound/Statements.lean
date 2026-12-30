import AbcConjecture.NumberFields.Plan.Part01
import AbcConjecture.NumberFields.Statement.Explicit
import AbcConjecture.NumberFields.TowerBound.Bounds

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.Tower
open E AbcFoundations AbcFoundations.Heights MvPolynomial UniformInequality
open AbcFoundations.WittJets (LatticeWord Scale)

def ShapesBelow (C : ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ], ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (F : ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s a k : ℕ), Fintype.card ι ≤ a → Fintype.card κ ≤ a →
    Fintype.card φ ≤ a → 0 < n → n ≤ a → s ≤ a → a ≤ k → C ι κ φ n s k (F a k) (F a k)

def TowerBound : Prop :=
  ∀ d t : ℕ, fieldConstant d t < AbcVojtaHyperbolicity.tower 3 (10 ^ 5 * 2 ^ d * (t + 2) - 1)

end AbcNumberFields.Tower
