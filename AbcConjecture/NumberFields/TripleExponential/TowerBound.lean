import AbcConjecture.NumberFields.TripleExponential.Main
import AbcConjecture.NumberFields.TowerBound.SizeBound

namespace AbcNumberFields.Three
open E UniformInequality E.TowerBound Elimination
open Tower (below_pow_of_le_two_pow)

theorem below_lift {y c y' a : ℕ} (h : Below 0 y c a) (le : y + c ≤ y') : Below 0 y' 0 a :=
  le_trans h (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos le))

theorem below_of_le_two_pow {y i a : ℕ} (h : a ≤ 2 ^ i) (le : i ≤ y) : Below 0 y 0 a :=
  below_of_le (h.trans (Nat.pow_le_pow_right two_pos le))

theorem below_dictionaryNatBound {y i a K : ℕ} (hy : 20 ≤ y) (ha : a ^ 2 ≤ 2 ^ i) (hi : i ≤ y)
    (hb : Below 0 y 0 ((2 * a ^ 2) ^ a ^ 2)) (hK : Below 0 y 0 K) : Below 0 (y + 3 * i + 100) 0 (EffectiveCorrespondence.dictionaryNatBound (a ^ 2) a K) := by
  have n := @below_const 0 y hy
  have one : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have b : Below 0 y 0 (a ^ 2) := below_of_le_two_pow ha hi
  have A : Below 0 y 0 a := b.of_le (Nat.le_self_pow two_ne_zero a)
  have E := ((((n 100).mul (b.add (n 1))).mul hK).mul ((((((n (10 ^ 4)).mul (b.pow 2)).mul hb).mul hK).add (n 1)))).mono
    (c' := 20) (by decide)
  have Ab := (((n 4).mul A).mul (((n 5).add ((b.add (n 2)).mul E)).add ((n 2).mul b))).mono (c' := 30) (by decide)
  have H := below_pow_of_le_two_pow
    (((below_pow_of_le_two_pow (n 3) (show 25 + a ^ 2 ≤ 2 ^ (i + 5) by rw [pow_add]; omega)).mul
      (below_pow_of_le_two_pow E (show a ^ 2 + 2 ≤ 2 ^ (i + 5) by rw [pow_add]; omega))).mono (c' := 22) (by decide))
    (show 8 * a ^ 2 ≤ 2 ^ (i + 3) by rw [pow_add]; omega)
  have up : ∀ {c z : ℕ}, Below 0 y c z → c ≤ 30 → Below 0 (y + 2 * i + 30) 0 z := fun h hc => below_lift h (by omega)
  have Y := (((((((up (n 7) (by decide)).mul (up A (by decide))).mul (below_lift H (by omega))).mul
    (up b (by decide))).mul ((up E (by decide)).pow 3)).mul ((up Ab le_rfl).pow 2))).mono (c' := 20) (by decide)
  have Z := below_pow_of_le_two_pow Y (show 2 * a ^ 2 ≤ 2 ^ (i + 1) by rw [pow_add]; omega)
  have X := (((((n 100).mul b).mul A).mul (E.pow 3)).mul Ab).mono (c' := 40) (by decide)
  exact below_lift ((((below_lift X (show _ ≤ y + 3 * i + 60 by omega)).mul (below_lift Z (by omega))).add
    (below_lift (n 100) (by omega))).mono (c' := 4) (by decide)) (by omega)

end AbcNumberFields.Three
