import GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Twist.GradedFamilies
import GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Realisation.OperatorMatrixRank
import GaussianModel.SteinbergRankThree.LineBundles.Product.Length.Interiors
import GaussianModel.SteinbergRankThree.LineBundles.Product.ThetaKoszul.KoszulComplexes
import GaussianModel.SteinbergRankThree.Lamination.Dimension.Module.Main

noncomputable section
namespace SteinbergRankThree.Isogeny.Leading
open GaussianFoundations Maass RankTwoForms Lam Bundles World MulOpposite Submodule
open scoped ENNReal

variable [Datum] {K : Lin} [Tensor K] [ValuedField K] {V W G α β : Type} [AddCommGroup V] [Module (Bop K)ᵐᵒᵖ V] [AddCommGroup W] [Module (Bop K)ᵐᵒᵖ W]
  [AddCommMonoid G] [Fintype β] {A B : Submodule (UnitBallSubring₆ K) V}

def latticeDim (A : Submodule (UnitBallSubring₆ K) V) : ℝ≥0∞ := dim (span (Bop K)ᵐᵒᵖ (A : Set V))

@[gcongr] theorem latticeDim_mono (l : A ≤ B) : latticeDim A ≤ latticeDim B := dim_mono (span_mono l)

@[simp] theorem latticeDim_bot : latticeDim (⊥ : Submodule (UnitBallSubring₆ K) V) = 0 := by simp [latticeDim]

def act (M : Matrix α β (Module.End (Bop K)ᵐᵒᵖ V)) : (β → V) →ₗ[UnitBallSubring₆ K] α → V := .pi fun r => ∑ c, (M r c).restrictScalars _ ∘ₗ .proj c

@[simp] theorem act_apply (M : Matrix α β (Module.End (Bop K)ᵐᵒᵖ V)) (s r) : act M s r = ∑ c, M r c (s c) := by simp [act]

variable {q : Fin 2 → Module.End (Bop K)ᵐᵒᵖ V}

end SteinbergRankThree.Isogeny.Leading
