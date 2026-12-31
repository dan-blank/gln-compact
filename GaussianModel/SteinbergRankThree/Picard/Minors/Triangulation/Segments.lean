import GaussianModel.SteinbergRankThree.Picard.Minors.Triangulation.PiecewiseLinear

noncomputable section

namespace SteinbergRankThree.Picard.Minors.Mesh

open Half Vertex Function Set

variable [Datum] {ι : Type} {M : Mesh ι} {f : Pt ι → ℝ} {x y z o : Pt ι}

def Face (x z : Pt ι) : Prop := ∀ i u, x i u ≠ 0 → z i u ≠ 0

end SteinbergRankThree.Picard.Minors.Mesh
