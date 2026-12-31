import AbcConjecture.NumberFields.Vojta.TripleExponential.SectionFormula
import AbcConjecture.NumberFields.Vojta.TripleExponential.Jets
import AbcConjecture.NumberFields.OneSidedEstimates.Main
import AbcConjecture.NumberFields.Elimination.Bounds

namespace AbcNumberFields.V.Four
open AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.EffectiveHeightInequalities.Gate

def EliminationPowerOf : Prop := Taylor.ClearRing → Elimination.Elim → ∀ a G G', Step a G G' → EliminationPower a G'

def level (a i : ℕ) : ℕ → ℕ := (fair a)^[9 ^ i]

variable {a i j : ℕ}

theorem step_of_le (laws : PolyDominatingIterateLaws) {G : ℕ → ℕ} (h : ∀ b, level a (i + 1) b ≤ G b) : Step a (level a i) G :=
  ((laws a).2.2 _ (laws a).1).2.2.2 i G h

theorem step_level (laws : PolyDominatingIterateLaws) (h : i < j := by norm_num) : Step a (level a i) (level a j) :=
  step_of_le laws fun b => ((laws a).2.2 _ (laws a).1).1 _ _ b b (Nat.pow_le_pow_right (by norm_num) h) le_rfl

end AbcNumberFields.V.Four
