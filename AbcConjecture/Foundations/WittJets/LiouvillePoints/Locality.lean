module

public import AbcConjecture.Foundations.WittJets.LiouvillePoints.OrderClasses
import AbcConjecture.Foundations.WittJets.LiouvillePoints.InterlacingWeights.Weights

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AbcFoundations.Heights
open OrderLadder

theorem interlace_orderClassWeight {n : ℕ} (o : Fin n) (i : ℕ) : Interlace (orderClassWeight o (i + 1)) (orderClassWeight o i) := by
  have up : ∀ l, lev (orderClassWeight o (i + 1)) l ≤ lev (orderClassWeight o i) l + 1 := fun l => by
    rw [orderClassWeight_succ, lev_add, lev_sing]
    split_ifs <;> simp
  refine fun l => ⟨?_, up l, ?_⟩
  · rw [orderClassWeight_succ, lev_add]
    exact le_self_add
  · rcases lt_or_ge l o with h | h
    · have := lev_succ (orderClassWeight o i) ⟨l, by omega⟩
      rw [orderClassWeight, ite_eq_right (Fin.ne_of_lt h), ite_eq_left (Fin.lt_def.2 h), add_comm] at this
      exact (up (l + 1)).trans this.ge
    · rw [lev_orderClassWeight_of_lt o _ (by omega)]
      exact zero_le

end AbcFoundations.Heights
