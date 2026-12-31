import GaussianModel.SteinbergRankThree.Adic.OperatorNorm

noncomputable section
namespace SteinbergRankThree.Bundles
open GaussianFoundations Maass RankTwoForms ValuedField MulOpposite
open scoped ENNReal

variable [Datum] {K : Lin} [Tensor K] [ValuedField K]

variable (K) in
def UnitBallSubring₆ : Subring (Bop K)ᵐᵒᵖ where
  carrier := {a | ‖a.unop‖ ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' := by simp
  add_mem' {a b} h k := (IsUltrametricDist.norm_add_le_max a.unop b.unop).trans (max_le h k)
  mul_mem' {a b} h k := (norm_mul_le b.unop a.unop).trans ((mul_le_of_le_one_right (norm_nonneg _) h).trans k)

theorem mem_unitBallSubring_iff {a : (Bop K)ᵐᵒᵖ} : a ∈ UnitBallSubring₆ K ↔ ‖a.unop‖ ≤ 1 := .rfl

end SteinbergRankThree.Bundles
