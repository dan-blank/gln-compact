module

public import AbcConjecture.Foundations.WittJets.LiouvillePoints.FiltrationEmbedding
import AbcConjecture.Foundations.Places.MergeDefects.Steps
import AbcConjecture.Foundations.Heights.TameOperations.RoundingAndShifts

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace AbcFoundations.Heights.ChainSums
open HCone

section Labels
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {y y' : M.F} {ρ ρ' : ℕ}

theorem intLab_ind (U : M.Sub Unit) : HarderNarasimhan.IsIntegerLabel (Fil.ind U : M.F) 1 := by
  refine ⟨fun a => ?_, Fil.ind_step_of_nonpos U (by simp), Fil.ind_step_of_one_lt U (by simp)⟩
  have low : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by exact_mod_cast Int.ceil_le (z := 0)
  have high : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by exact_mod_cast Int.ceil_le (z := 1)
  simp only [Fil.ind_step, low, high]
end Labels

end AbcFoundations.Heights.ChainSums
