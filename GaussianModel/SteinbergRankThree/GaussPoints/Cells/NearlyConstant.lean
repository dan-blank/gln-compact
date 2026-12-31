import GaussianModel.SteinbergRankThree.GaussPoints.Cells.Defs
import GaussianModel.SteinbergRankThree.Surface.Variety
import GaussianModel.RankTwo.Foundations.LatticeBases.ReducedTests

noncomputable section
namespace SteinbergRankThree.Gauss.Cell
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Divisor Filter Topology RankTwoForms RankTwoForms.ValuedField Hodge
open scoped ENNReal NNReal

variable {F : Lin} [Tensor F] [Complete F] [IsRich F] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface F G P} (v : S.Var)
  {ψ : Profile G} {δ : ℝ} {u : G}

def Local (Γ : Cell F) (C : ℝ) (O : Set G) (𝒜 : Set (F.Sub Unit)) (δ : ℝ) : Prop :=
  ∀ ⦃k : SubField F⦄ ⦃B : Fibre k⦄ (y : B.Rat) (w : B.Arc), ∀ θ > 0,
    ENNReal.ofReal (C * θ) ≤ Γ.order y w → ∃ u ∈ O, ∀ A ∈ 𝒜, excMod θ (w.j (y.x (v.act u A))) (w.x A) ≤ δ

variable [v.Pointed] (top : v.field = ⊤)
include top

end SteinbergRankThree.Gauss.Cell
