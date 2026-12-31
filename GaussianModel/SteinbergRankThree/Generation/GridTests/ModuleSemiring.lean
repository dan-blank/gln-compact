import Mathlib.Algebra.Order.Kleene
import Mathlib.Algebra.Ring.Subsemiring.Basic
import Mathlib.Tactic

namespace SteinbergRankThree.CoordinateGeneration.Patch

variable {Q : Type*} [IdemCommSemiring Q]

variable (Q) in
structure Modulus where
  (A Z : Q)
  one_le : 1 ≤ A
  mul_le : A * A ≤ A
  null : A * Z ≤ Z

def Modulus.ring (μ : Modulus Q) : Subsemiring Q where
  carrier := {a | a * μ.Z ≤ μ.Z}
  one_mem' := (one_mul _).le
  zero_mem' := by simp
  add_mem' a b := (add_mul ..).trans_le (add_le a b)
  mul_mem' a b := (mul_assoc ..).trans_le ((mul_le_mul' le_rfl b).trans a)

def Mod (μ : Modulus Q) : Type _ := μ.ring

variable {μ : Modulus Q}

instance : CommSemiring (Mod μ) := inferInstanceAs (CommSemiring μ.ring)

def Mod.val : Mod μ →+* Q := μ.ring.subtype

instance : Preorder (Mod μ) where
  le a b := a.val ≤ μ.A * b.val + μ.Z
  le_refl a := (le_mul_of_one_le_left' μ.one_le).trans le_self_add
  le_trans a b c h k := h.trans <| add_le (by grw [k, mul_add, ← mul_assoc, μ.mul_le, μ.null]) le_add_self

namespace Mod
variable {a b c l m : Mod μ} {N : ℕ}

theorem le_def : a ≤ b ↔ a.val ≤ μ.A * b.val + μ.Z := .rfl
theorem of_le_add (h : a.val ≤ b.val + μ.Z) : a ≤ b := h.trans (add_le_add (le_mul_of_one_le_left' μ.one_le) le_rfl)
theorem of_le (h : a.val ≤ b.val) : a ≤ b := of_le_add (h.trans le_self_add)
instance : MulLeftMono (Mod μ) := ⟨fun c a b h => by
  have k : c.val * μ.Z ≤ μ.Z := c.2
  grw [le_def, map_mul, map_mul, le_def.1 h, mul_add, k, mul_left_comm]⟩

protected theorem add_le (h : a ≤ c) (k : b ≤ c) : a + b ≤ c := add_le (le_def.1 h) k
theorem le_left : a ≤ a + b := of_le le_self_add
theorem le_right : b ≤ a + b := of_le le_add_self
instance : AddLeftMono (Mod μ) := ⟨fun _ _ _ h => Mod.add_le le_left (le_trans h le_right)⟩

end Mod
end SteinbergRankThree.CoordinateGeneration.Patch
