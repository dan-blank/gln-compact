import ForMathlib.CommutativeAlgebra.Affine.Nullstellensatz

open Filter Function Matrix Set Topology
open scoped MatrixGroups Pointwise Real

namespace Matrix.SpecialLinearGroup

def translation : AddChar ℝ SL(2, ℝ) where
  toFun t := ⟨!![1, t; 0, 1], by simp⟩
  map_zero_eq_one' := Subtype.ext one_fin_two.symm
  map_add_eq_mul' s t := Subtype.ext (show _ = !![1, s; 0, 1] * !![1, t; 0, 1] by simp [add_comm])

@[simp] theorem coe_translation (t : ℝ) : (translation t).1 = !![1, t; 0, 1] := rfl

end Matrix.SpecialLinearGroup

open Matrix.SpecialLinearGroup

namespace Subgroup

structure HasWidthOneCusp (Γ : Subgroup SL(2, ℝ)) : Prop where
  translation_mem : translation 1 ∈ Γ
  eq_translation {γ} : γ ∈ Γ → γ 1 0 = 0 → ∃ n : ℤ, γ = translation n ∨ γ = -translation n
  one_le {γ} : γ ∈ Γ → γ 1 0 ≠ 0 → 1 ≤ |γ 1 0|

variable {Y : Type} [TopologicalSpace Y] {Γ : Y → Subgroup SL(2, ℝ)} {y₀ : Y}

variable {H : Type} [Group H] [MulAction H Y] [ContinuousConstSMul H Y]
  (invariant : ∀ (h : H) y, Γ (h • y) = Γ y)

end Subgroup
