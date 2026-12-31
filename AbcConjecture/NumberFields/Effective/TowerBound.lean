import AbcConjecture.NumberFields.Statement.Explicit
import AbcConjecture.NumberFields.Plan.Part01
import AbcConjecture.NumberFields.IntegralCoordinates.Defs
import AbcConjecture.NumberFields.FieldSide.Statements
import AbcConjecture.NumberFields.Effective.Correspondence.Constants
import AbcConjecture.NumberFields.Effective.Certificate.Defs

namespace AbcNumberFields.E
open UniformInequality AbcVojtaHyperbolicity

namespace TowerBound

theorem tower_add_le (h y c : ℕ) : tower h y + c ≤ tower h (y + c) := by
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    refine le_trans ?_ (Nat.pow_le_pow_right two_pos ih)
    have h1 : c < 2 ^ c := Nat.lt_two_pow_self
    have h2 : 0 < 2 ^ tower h y := Nat.two_pow_pos _
    rw [tower, pow_add]
    nlinarith

theorem tower_mono (h : ℕ) {y y' : ℕ} (hy : y ≤ y') : tower h y ≤ tower h y' := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hy
  exact (Nat.le_add_right _ c).trans (tower_add_le h y c)

theorem le_tower (h y : ℕ) : y ≤ tower h y := by
  simpa using (Nat.le_add_left y _).trans (tower_add_le h 0 y)

def Below (h y c a : ℕ) : Prop := a ≤ 2 ^ 2 ^ tower h (y + c)

variable {h y c c' a b : ℕ}

theorem Below.mono (ha : Below h y c a) (hc : c ≤ c') : Below h y c' a :=
  ha.trans (tower_mono (h + 2) (Nat.add_le_add_left hc y))
theorem Below.of_le (ha : Below h y c a) (hb : b ≤ a) : Below h y c b := hb.trans ha
theorem below_of_le (ha : a ≤ 2 ^ (y + c)) : Below h y c a :=
  ha.trans (Nat.pow_le_pow_right two_pos (le_tower (h + 1) _))
theorem below_const (hy : 20 ≤ y) (a : ℕ) (ha : a ≤ 2 ^ 20 := by norm_num) : Below h y 0 a :=
  below_of_le (ha.trans (Nat.pow_le_pow_right two_pos hy))
theorem Below.pow (ha : Below h y c a) (e : ℕ) : Below h y (c + e) (a ^ e) := by
  refine (Nat.pow_le_pow_left ha e).trans ?_
  rw [← pow_mul, ← add_assoc]
  refine Nat.pow_le_pow_right two_pos (le_trans ?_ (Nat.pow_le_pow_right two_pos (tower_add_le h _ e)))
  rw [pow_add]
  exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
theorem Below.mul (ha : Below h y c a) (hb : Below h y c' b) : Below h y (max c c' + 2) (a * b) :=
  (Below.pow (a := 2 ^ 2 ^ tower h (y + max c c')) le_rfl 2).of_le
    ((Nat.mul_le_mul (ha.mono (le_max_left c c')) (hb.mono (le_max_right c c'))).trans (sq _).ge)
theorem Below.add (ha : Below h y c a) (hb : Below h y c' b) : Below h y (max c c' + 2) (a + b) := by
  refine (Below.pow (a := 2 ^ 2 ^ tower h (y + max c c')) le_rfl 2).of_le
    ((Nat.add_le_add (ha.mono (le_max_left c c')) (hb.mono (le_max_right c c'))).trans ?_)
  rw [sq, ← two_mul]
  exact Nat.mul_le_mul_right _ (Nat.le_self_pow (Nat.two_pow_pos _).ne' 2)
theorem Below.rebase (ha : Below h y c a) : Below h (y + c) 0 a := ha
variable (hy : 20 ≤ y) {k : ℕ} (hk : Below h y 0 k)
include hy hk

omit hy hk

end TowerBound
open TowerBound

end AbcNumberFields.E
