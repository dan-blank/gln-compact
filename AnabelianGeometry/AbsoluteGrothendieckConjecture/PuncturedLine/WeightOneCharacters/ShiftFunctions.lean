import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Algebra.Group.MinimalAxioms

namespace AbsoluteGrothendieck.PuncturedLineGroup.WeightOneCharacters
noncomputable section

@[ext] structure ShiftSemidirectProduct (M : ℕ) (A : Type) : Type where
  r : ZMod M → A
  z : ZMod M

variable {M : ℕ} {A B : Type} [AddCommGroup A] [AddCommGroup B]

instance : Mul (ShiftSemidirectProduct M A) := ⟨fun u v => ⟨fun j => u.r j + v.r (j - u.z), u.z + v.z⟩⟩
instance : One (ShiftSemidirectProduct M A) := ⟨⟨fun _ => 0, 0⟩⟩
instance : Inv (ShiftSemidirectProduct M A) := ⟨fun u => ⟨fun j => - u.r (j + u.z), - u.z⟩⟩
@[simp] theorem tw_mul_r (u v : ShiftSemidirectProduct M A) (j : ZMod M) : (u * v).r j = u.r j + v.r (j - u.z) := rfl
@[simp] theorem tw_mul_z (u v : ShiftSemidirectProduct M A) : (u * v).z = u.z + v.z := rfl
@[simp] theorem tw_one_r (j : ZMod M) : (1 : ShiftSemidirectProduct M A).r j = 0 := rfl
@[simp] theorem tw_one_z : (1 : ShiftSemidirectProduct M A).z = 0 := rfl
@[simp] theorem tw_inv_r (u : ShiftSemidirectProduct M A) (j : ZMod M) : u⁻¹.r j = - u.r (j + u.z) := rfl
@[simp] theorem tw_inv_z (u : ShiftSemidirectProduct M A) : u⁻¹.z = - u.z := rfl

instance : Group (ShiftSemidirectProduct M A) := Group.ofLeftAxioms
  (fun u v w => by ext <;> simp [add_assoc, sub_sub]) (fun u => by ext <;> simp) fun u => by ext <;> simp

instance [NeZero M] [Finite A] : Finite (ShiftSemidirectProduct M A) :=
  Finite.of_injective (fun u : ShiftSemidirectProduct M A => (u.r, u.z)) fun _ _ h => ShiftSemidirectProduct.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

variable {p : ℕ} [Fact p.Prime]

end
end AbsoluteGrothendieck.PuncturedLineGroup.WeightOneCharacters
