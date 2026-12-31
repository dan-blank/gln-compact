module

public import AbcConjecture.Foundations.Heights.PairSizes.Shear
public import AbcConjecture.Foundations.Heights.PairSizes.BlockResidues
public import AbcConjecture.Foundations.Heights.LimitSpace.CongruentVariables

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AbcFoundations.Heights.RealPlace
open Function (update update_self update_of_ne update_idem update_comm)

variable {R : Regime} {ρ : Type} [Fintype ρ] [DecidableEq ρ] {V : ρ → IntVariableSeq} {z : ρ → ℕ → ℝ}

structure Sizes (R : Regime) (u : ℕ → ℕ) (z : ρ → ℕ → ℝ) (α p q γ : ρ) : Prop where
  αp : α ≠ p
  αq : α ≠ q
  αγ : α ≠ γ
  pq : p ≠ q
  qγ : q ≠ γ
  pair : ∀ᶠ i in (R.U : Filter ℕ), z p i = z q i + 2 * Real.log (R.J i) ∧ Real.log (u i) + Real.log (R.J i) ≤ z q i
  top : ∀ᶠ i in (R.U : Filter ℕ), z p i + Real.log (u i) + Real.log (R.J i) ≤ z α i
  low : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z q i

variable {u : ℕ → ℕ} {α p q γ : ρ}

variable {a b c : ℕ → ℕ} (W : LimitHeightInequalities R a b c) {w : ρ × Fin R.n → ℝ≥0}

end AbcFoundations.Heights.RealPlace
