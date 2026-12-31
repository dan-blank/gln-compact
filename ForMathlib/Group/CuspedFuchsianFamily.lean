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

section Limit

variable {κ : Type*} {Γ Δ : κ → Subgroup SL(2, ℝ)} {Λ : Subgroup SL(2, ℝ)} {l : Filter κ} {R : ℝ}

variable (Γ l) in
def clusterPoints : Set SL(2, ℝ) := {γ | ∃ᶠ q in l ×ˢ 𝓝 γ, q.2 ∈ Γ q.1}

open UpperHalfPlane in
variable (Λ R) in
def IsGeneratedWithin : Prop := Λ ≤ closure {γ ∈ Λ | γ • I ∈ Metric.closedBall I R}

end Limit

variable {Y : Type} [TopologicalSpace Y] {Γ : Y → Subgroup SL(2, ℝ)} {y₀ : Y}

variable (Γ) in
structure IsContinuousFamily : Prop where
  hasWidthOneCusp (y) : (Γ y).HasWidthOneCusp
  clusterPoints_eq {y} {𝒰 : Ultrafilter Y} : ↑𝒰 ≤ 𝓝 y → clusterPoints Γ 𝒰 = Γ y
  exists_isGeneratedWithin (y) : ∃ R, ∀ᶠ y' in 𝓝 y, (Γ y').IsGeneratedWithin R

variable {H : Type} [Group H] [MulAction H Y] [ContinuousConstSMul H Y]
  (invariant : ∀ (h : H) y, Γ (h • y) = Γ y)

end Subgroup
