module

public import AbcConjecture.Foundations.WittJets.LiouvillePoints.OrderClasses

@[expose] public section

open scoped NNReal BigOperators

namespace AbcFoundations.Heights.OrderLadder

variable {n : ℕ} (o : Fin n)

theorem lev_sing (t : ℝ≥0) (l : ℕ) : lev (sing o t) l = if l ≤ (o : ℕ) then t else 0 := by
  rw [lev, Finset.sum_eq_single o (fun j _ hj => by simp [sing, hj]) (by simp)]
  simp [sing]

theorem orderClassWeight_succ (i : ℕ) : orderClassWeight o (i + 1) = orderClassWeight o i + sing o 1 := by
  funext j
  simp only [orderClassWeight, sing, Pi.add_apply]
  split_ifs <;> simp

theorem lev_orderClassWeight_of_lt (i : ℕ) {l : ℕ} (h : (o : ℕ) < l) : lev (orderClassWeight o i) l = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  simp only [orderClassWeight, Fin.ext_iff, Fin.lt_def]
  split_ifs <;> first | omega | rfl

end AbcFoundations.Heights.OrderLadder
