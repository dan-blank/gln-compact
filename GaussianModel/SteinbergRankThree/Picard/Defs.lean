import GaussianModel.SteinbergRankThree.Picard.AdicFields
import GaussianModel.SteinbergRankThree.Descent.AlgebraicClasses.BoundedMultiplicity
import GaussianModel.SteinbergRankThree.Lamination.Cells.Grids
import GaussianModel.SteinbergRankThree.Lamination.Diagonals.Frame
import GaussianModel.SteinbergRankThree.Surface.Ultraproduct
import GaussianModel.SteinbergRankThree.Lamination.Forests.Frames
import GaussianModel.SteinbergRankThree.Lamination.Ideals.Sections
import GaussianModel.SteinbergRankThree.Separation.DiagonalIdeals
import GaussianModel.SteinbergRankThree.Lamination.FrameRank.TilingJets

noncomputable section

namespace SteinbergRankThree.Descent.Base
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Maass RankTwoForms MeasureTheory

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] (A : Base 𝔾)

variable {A} in
def Over.Adic (B : A.Over) (ξ : SitedFieldEmbedding A.k K) : Prop := ∃ (F : Lin) (_ : Tensor F) (_ : Complete F) (_ : IsRich F) (j : SitedFieldEmbedding K F) (i : SitedFieldEmbedding B.k F),
  Picard.Adic j ∧ i.comp B.base = j.comp ξ

end SteinbergRankThree.Descent.Base
