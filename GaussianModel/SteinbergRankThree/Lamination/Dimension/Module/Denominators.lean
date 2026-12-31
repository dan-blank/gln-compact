import GaussianModel.SteinbergRankThree.Lamination.Dimension.Module.Defs

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms ValuedField MulOpposite Filter Topology Lin.Sub

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {p : Bop K → Prop}

@[simp] theorem column_apply (v : ι → Bop K) (x) : column v x = fun i => Bop.val (v i) x () := by simp [column]

@[simp] theorem column_zero : column (0 : ι → Bop K) = 0 := by ext; simp

@[simp] theorem column_add (v w : ι → Bop K) : column (v + w) = column v + column w := by ext; simp

@[simp] theorem column_smul (a : (Bop K)ᵐᵒᵖ) (v : ι → Bop K) : column (a • v) = (column v).comp (Bop.val a.unop) := by
  ext; simp [MulOpposite.smul_eq_mul_unop]

@[simp] theorem column_unit (v : Unit → Bop K) : column v = Bop.val (v ()) := by ext; simp

end SteinbergRankThree.Lam
