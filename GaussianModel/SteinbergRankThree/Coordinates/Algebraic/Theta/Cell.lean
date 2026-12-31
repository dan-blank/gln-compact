import GaussianModel.SteinbergRankThree.Coordinates.Algebraic.Theta.TaylorPolynomial
import GaussianModel.SteinbergRankThree.Adic.Douglas
import GaussianModel.SteinbergRankThree.Lamination.Dimension.Subspaces

noncomputable section

namespace SteinbergRankThree.Coordinates.Theta
open Filter Topology GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half Lam MeasureTheory
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {ι : Type*}

def substitutionOp (L : Cuts K AffineLeaf AffineTransversal) (a : D) : L.End := L.app fun _ f y => f (slide (matL a) y)

def Avoids (L : Cuts K AffineLeaf AffineTransversal) (y : Bop K) : Prop := y.On (L.sites ∪ L.chart.sites)ᶜ

variable {L : Cuts K AffineLeaf AffineTransversal} {s : L.Fun} {S S' : Set AffineTransversal} {Z Z' : Set G} {z : Hs} {η η' r r' : ℝ} {A A' : Addr → ℝ} {y : Bop K}

@[simp] theorem substitutionOp_zero : substitutionOp L 0 = 1 := by simp [substitutionOp]

@[simp] theorem substitutionOp_substitutionOp (a b) (s : L.Fun) : substitutionOp L a (substitutionOp L b s) = substitutionOp L (a + b) s := by
  rw [← Module.End.mul_apply, substitutionOp, substitutionOp, ← Jets.app_comp (isOper_slide _) (isOper_slide _)]; simp [substitutionOp, add_comm]

namespace Avoids
variable (h : Avoids L y)
include h

theorem off : L.Off y := .of_on h (disjoint_compl_left.mono_right Set.subset_union_right)

end Avoids

end SteinbergRankThree.Coordinates.Theta
