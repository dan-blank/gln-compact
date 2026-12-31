import GaussianModel.SteinbergRankThree.Labels.Defs
import GaussianModel.SteinbergRankThree.Labels.SlowlyVaryingFunctions

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations Maass RankTwoForms Half Filter Matrix MeasureTheory
open scoped Kronecker Pointwise

variable [Datum] {σ : Scale} {U : σ → Type} [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)] {P : Type} [Leaf P]
  {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {n t : ℕ}

def NearDivisible (ε r : ℝ) (a : K.Map Unit Unit) : Prop := ∃ b, Divisible r b ∧ rk (a - b).range ≤ ε

variable (K) {Γ : Type} [Group Γ] [MulAction Γ P] {H : Type} [MulAction Γ H] [MeasureSpace H]

end SteinbergRankThree
