import GaussianModel.SteinbergRankThree.Surface.FunctionField

noncomputable section
namespace SteinbergRankThree.Surface
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Generation

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {ι : Type} [Finite ι] {V : Set G} {b : ℝ}

abbrev Ground.Tiny.block {F : S.Ground} (p : ι → F.Tiny V b) (x : P) := Frame.block (fun i => (p i).T) (fun i => (p i).ψ) x

end SteinbergRankThree.Surface
