module

public import AbcConjecture.Foundations.WittJets.LiouvillePoints.FiltrationInterval.FiltrationCut
public import AbcConjecture.Foundations.WittJets.LiouvillePoints.ChainSums.Chain
import AbcConjecture.Foundations.Heights.TameOperations.RoundingAndShifts

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace AbcFoundations.Heights.FiltrationInterval
open HCone Fil

section Labels
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {y : M.F} {ρ : ℕ} (a : ℤ) (k : ℕ)

private theorem ceil_le_iff (c : ℝ) (n : ℤ) : ((⌈c⌉ : ℤ) : ℝ) ≤ n ↔ c ≤ n := by exact_mod_cast Int.ceil_le

theorem intLab_rest (h : HarderNarasimhan.IsIntegerLabel y ρ) : HarderNarasimhan.IsIntegerLabel (rest a k y) (ρ + k) := by
  refine .of_within (fun c => ?_) ((within_rest h.within).mono (by simp))
  simp only [rest_step, NNReal.coe_natCast, ceil_le_iff, ← h.1 c]
  rw [h.1 (c + k), Int.ceil_add_natCast, Int.cast_add, Int.cast_natCast]

end Labels

end AbcFoundations.Heights.FiltrationInterval
