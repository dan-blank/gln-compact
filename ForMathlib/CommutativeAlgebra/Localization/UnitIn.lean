import ForMathlib.Compatibility02.Lemmas

def IsUnitIn {F S : Type*} [Field F] [SetLike S F] (A : S) (x : F) : Prop :=
  x ≠ 0 ∧ x ∈ A ∧ x⁻¹ ∈ A

namespace IsUnitIn

variable {F S : Type*} [Field F] [SetLike S F] {A : S} {x y : F}

theorem ne_zero (hx : IsUnitIn A x) : x ≠ 0 := hx.1

theorem mem (hx : IsUnitIn A x) : x ∈ A := hx.2.1

theorem inv_mem (hx : IsUnitIn A x) : x⁻¹ ∈ A := hx.2.2

theorem inv (hx : IsUnitIn A x) : IsUnitIn A x⁻¹ :=
  ⟨inv_ne_zero hx.ne_zero, hx.inv_mem, by simpa using hx.mem⟩

variable [SubmonoidClass S F]

theorem one : IsUnitIn A (1 : F) := ⟨one_ne_zero, one_mem A, by simp⟩

theorem mul (hx : IsUnitIn A x) (hy : IsUnitIn A y) : IsUnitIn A (x * y) :=
  ⟨mul_ne_zero hx.ne_zero hy.ne_zero, mul_mem hx.mem hy.mem,
    mul_inv x y ▸ mul_mem hx.inv_mem hy.inv_mem⟩

end IsUnitIn

variable {F S : Type*} [Field F] [SetLike S F] [SubmonoidClass S F] {A : S} {a : A}

theorem IsUnit.isUnitIn (ha : IsUnit a) : IsUnitIn A (a : F) := by
  obtain ⟨b, hb⟩ := ha.exists_right_inv
  have hab : (a : F) * b = 1 := congrArg Subtype.val hb
  have inv_mem : (a : F)⁻¹ ∈ A := inv_eq_of_mul_eq_one_right hab ▸ b.2
  exact ⟨left_ne_zero_of_mul_eq_one hab, a.2, inv_mem⟩

theorem isUnitIn_iff_isUnit : IsUnitIn A (a : F) ↔ IsUnit a :=
  ⟨fun ha ↦ .of_mul_eq_one ⟨_, ha.inv_mem⟩ (Subtype.ext (mul_inv_cancel₀ ha.ne_zero)),
    IsUnit.isUnitIn⟩
