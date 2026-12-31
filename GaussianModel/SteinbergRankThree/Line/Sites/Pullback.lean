import GaussianModel.SteinbergRankThree.Line.Addresses
import GaussianModel.MaassForms.Curve.Divisor

noncomputable section
namespace SteinbergRankThree.Line
open GaussianFoundations.Ideles (Place)
open Maass Filter Topology
variable {K : Type} [Field K] [NumberField K] {v : Place K} (g h : (Away v)ˣ) (A B : Div v) (α β : Profile (Shift v)) (u : Away v)

@[simp] theorem pull_one : pull 1 A = A := Divisor.ext (by simp)
theorem pull_mul : pull (g * h) A = pull h (pull g A) := Divisor.ext (by simp [mul_smul])
@[simp] theorem pull_inv_pull : pull g⁻¹ (pull g A) = A := by simp [← pull_mul]
@[simp] theorem pull_pull_inv : pull g (pull g⁻¹ A) = A := by simp [← pull_mul]
theorem pull_injective : Function.Injective (pull g) := Function.LeftInverse.injective (pull_inv_pull g)
@[simp] theorem pull_zero : pull g 0 = 0 := rfl
@[simp] theorem pull_add : pull g (A + B) = pull g A + pull g B := rfl
@[simp] theorem pull_sub : pull g (A - B) = pull g A - pull g B := rfl
@[simp] theorem pull_sup : pull g (A ⊔ B) = pull g A ⊔ pull g B := rfl
@[simp] theorem pull_inf : pull g (A ⊓ B) = pull g A ⊓ pull g B := rfl
@[simp] theorem pull_smul (c : ℝ) : pull g (c • A) = c • pull g A := rfl
@[simp] theorem pull_lower (δ) : pull g (A.lower δ) = (pull g A).lower δ := rfl
@[simp] theorem pull_sum {I : Type*} (s : Finset I) (A : I → Div v) : pull g (∑ i ∈ s, A i) = ∑ i ∈ s, pull g (A i) := Divisor.ext (by simp)
@[simp] theorem pullProfile_one : pullProfile 1 α = α := pull_one α
@[simp] theorem pullProfile_inv_pull : pullProfile g⁻¹ (pullProfile g α) = α := pull_inv_pull g α
@[simp] theorem pullProfile_pull_inv : pullProfile g (pullProfile g⁻¹ α) = α := pull_pull_inv g α
@[simp] theorem pullProfile_zero : pullProfile g 0 = 0 := rfl
@[simp] theorem pullProfile_add : pullProfile g (α + β) = pullProfile g α + pullProfile g β := rfl
@[simp] theorem pullProfile_smul (c : ℝ) : pullProfile g (c • α) = c • pullProfile g α := rfl
@[simp] theorem pullProfile_star : pullProfile g α.star = (pullProfile g α).star := Divisor.ext (shift.surjective.forall.2 (by simp))

theorem map_smul_cocompact : map (g • ·) (cocompact (Away v)) = cocompact _ := (Homeomorph.smul g).map_cocompact
variable {g A B α}

@[simp] theorem pull_le_pull : pull g A ≤ pull g B ↔ A ≤ B := ((MulAction.surjective g).forall (p := fun u => A u ≤ B u)).symm
@[gcongr] theorem pull_mono (h : A ≤ B) : pull g A ≤ pull g B := pull_le_pull.2 h
@[simp] theorem pull_eq_zero : pull g A = 0 ↔ A = 0 := (pull_injective g).eq_iff' rfl
@[simp] theorem disjoint_pull : Disjoint (pull g A) (pull g B) ↔ Disjoint A B := by simp only [disjoint_iff, ← pull_inf, Divisor.bot_eq_zero, pull_eq_zero]

end SteinbergRankThree.Line
