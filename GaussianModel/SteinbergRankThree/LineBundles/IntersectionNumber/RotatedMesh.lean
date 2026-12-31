import GaussianModel.SteinbergRankThree.LineBundles.IntersectionNumber.JointMesh
import GaussianModel.SteinbergRankThree.LineBundles.CellDecomposition.Main

noncomputable section

namespace SteinbergRankThree.Bundles.Number

open Half Half.Vertex Lam Set MeasureTheory

variable [Datum] {I A B : Type} (r : I → ZMod 3)

variable [TatePeriod] [Fintype I] [Fintype B]

variable (B) in
@[irreducible] def turned : Mesh (Pt I B) (ProductGroup I B) (ProductVertex I B) := .total fun k => (Picking.pi fun c => pickingOf (k + Sum.elim r 0 c) c).mesh

@[simp] theorem depth_turned : (turned B r).depth = 3 := by simp [turned]

end SteinbergRankThree.Bundles.Number
