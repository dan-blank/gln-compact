import GaussianModel.SteinbergRankThree.GaussPoints.CellLists.NearlyGenericPoints
import GaussianModel.SteinbergRankThree.GaussPoints.PeriodicPointCount.NearlyConstantFactor
import GaussianModel.SteinbergRankThree.Surface.FatPointVanishing
import GaussianModel.SteinbergRankThree.Surface.Variety
import GaussianModel.SteinbergRankThree.HodgeIndex.Packing.Main
import GaussianModel.SteinbergRankThree.GaussPoints.CellLists.Defs
import GaussianModel.SteinbergRankThree.GaussPoints.MultiplicityLaws
import GaussianModel.SteinbergRankThree.GaussPoints.Cells.NearlyConstant
import GaussianModel.SteinbergRankThree.GaussPoints.Cells.Image
import GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Ideals.TermOrders
import GaussianModel.SteinbergRankThree.GaussPoints.CellLists.LetterProducts
import GaussianModel.SteinbergRankThree.GaussPoints.CellLists.NearlyGenericTubes
import GaussianModel.SteinbergRankThree.GaussPoints.Cells.NearlyConstant

noncomputable section
namespace SteinbergRankThree.Gauss.Lists
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Divisor Filter Topology Fibre RankTwoForms RankTwoForms.ValuedField Hodge Hodge.Variety
open Cell (image)
open scoped ENNReal NNReal

variable {F : Lin} [Tensor F] {A : F.Sub Unit} {δ : ℝ} {Λ : Cell F}

def Near (Γ : Cell F) (A : F.Sub Unit) (δ : ℝ) : Prop := ∀ ⦃k : SubField F⦄ ⦃B : Fibre k⦄ (y : B.Rat) (w), Γ.order y w ≠ 0 → w.centre.gap y A ≤ δ

variable [Complete F] [IsRich F] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface F G P} {v : S.Var} [v.Pointed] {s : v.Stage} {ζ : Profile G}

variable [SmallTileData G]

end SteinbergRankThree.Gauss.Lists
