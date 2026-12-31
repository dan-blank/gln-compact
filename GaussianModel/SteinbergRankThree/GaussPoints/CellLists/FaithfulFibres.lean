import GaussianModel.SteinbergRankThree.GaussPoints.PointTypes.Basic

noncomputable section
namespace SteinbergRankThree.Gauss.Fibre
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField

variable {F F' : Lin} [Tensor F] [Tensor F'] {k : SubField F} {k' : SubField F'} {X Y : F.Sub Unit}

variable (k) in
def faithful : Filter (Fibre k) :=
  ⨅ (X : F.Sub Unit) (Y) (_ : k X) (_ : k Y), comap (fun B : Fibre k => exc (B.c X) (B.c Y)) (𝓝 (exc X Y))

variable (e : SitedFieldEmbedding F F') (h : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : F.Sub ι⦄, k X → k' (e X))

abbrev restrict (B : Fibre k') [KeepsPackings (B.c.comp (e.toPoint.toPPoint k) h)] : Fibre k := { κ := B.κ, c := B.c.comp (e.toPoint.toPPoint k) h }

variable {B : Fibre k'} [KeepsPackings (B.c.comp (e.toPoint.toPPoint k) h)]

abbrev Rat.restrict (y : B.Rat) : (B.restrict e h).Rat := ⟨y.x.comp e.toPoint, fun m => y.const (h m)⟩

abbrev Pt.restrict (z : B.Pt) : (B.restrict e h).Pt := { κ := z.κ, j := z.j, x := z.x.comp e.toPoint, const m := z.const (h m) }

abbrev Arc.restrict (w : B.Arc) : (B.restrict e h).Arc := @Arc.mk _ _ _ _ (w.toPt.restrict e h) w.valued w.trivial

end SteinbergRankThree.Gauss.Fibre
