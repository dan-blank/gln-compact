import GaussianModel.SteinbergRankThree.GaussPoints.CellLists.FaithfulFibres
import GaussianModel.SteinbergRankThree.GaussPoints.OrderCalculus.Orders
import GaussianModel.SteinbergRankThree.GaussPoints.Cells.Image
import GaussianModel.SteinbergRankThree.Frobenius.Pushforward

noncomputable section
namespace SteinbergRankThree.Gauss.Lists
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Fibre Hodge Hodge.Variety
open Cell (image)
open scoped ENNReal NNReal

variable {F F' : Lin} [Tensor F] [Tensor F'] {X Y : Sys F} {a b c : Letters F}

theorem order_map {k : SubField F} {k' : SubField F'} (e : SitedFieldEmbedding F F') (h : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : F.Sub ι⦄, k X → k' (e X)) {B : Fibre k'}
    [KeepsPackings (B.c.comp (e.toPoint.toPPoint k) h)] (Γ : Cell F) (y : B.Rat) (w : B.Arc) :
    (Γ.map e).order y w = Γ.order (y.restrict e h) (w.restrict e h) := by
  induction Γ with
  | piece => rfl
  | _ => simp [Cell.order, *]

variable [Complete F] {V : Hodge.Variety F}

end SteinbergRankThree.Gauss.Lists
