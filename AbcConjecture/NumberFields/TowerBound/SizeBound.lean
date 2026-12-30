import AbcConjecture.NumberFields.TowerBound.Bounds
import AbcConjecture.NumberFields.Effective.TowerBound

namespace AbcNumberFields.Tower
open E UniformInequality E.TowerBound

theorem below_pow_of_le_two_pow {y c a b j : ℕ} (ha : Below 0 y c a) (hb : b ≤ 2 ^ j) : Below 0 (y + j) c (a ^ b) := by
  have ha' : a ≤ 2 ^ 2 ^ (y + c) := ha
  change a ^ b ≤ 2 ^ 2 ^ (y + j + c)
  refine (Nat.pow_le_pow_left ha' b).trans ?_
  rw [← pow_mul, add_right_comm, pow_add 2 (y + c)]
  exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ hb)

end AbcNumberFields.Tower
