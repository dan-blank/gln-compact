module

public import AbcConjecture.Foundations.Heights.LimitSpace.FlatCones

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AbcFoundations.Heights.ShearWords
open Regime Function

variable {R : Regime} {σ : Type}

theorem below_smul {Y : IntVariableSeq} {N N' : ℕ → ℝ} (h : R.Below Y N) (u : IntegerSeq)
    (hu : ∀ᶠ i in (R.U : Filter ℕ), |(u i : ℝ)| * N i ≤ N' i) : R.Below (u • Y) N' := by
  refine IsNegligible₂.mono' h (Eventually.of_forall fun _ => measureReal_nonneg)
    (hu.mono fun i hi => measureReal_mono fun ω hω => ?_)
  rw [Set.mem_ofPred_eq, integerSeq_smul_apply, Int.cast_mul, abs_mul] at hω
  exact lt_of_mul_lt_mul_left (hi.trans_lt hω) (abs_nonneg _)

end AbcFoundations.Heights.ShearWords
