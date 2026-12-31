import GaussianModel.SteinbergRankThree.Surface.FatPointVanishing
import GaussianModel.SteinbergRankThree.Surface.Polarisation.Multiplicities
import GaussianModel.MaassForms.Variety.StableHull.CorankInOneField
import GaussianModel.SteinbergRankThree.Surface.Variety

namespace SteinbergRankThree.Descent.Relations
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Sys Hodge Surface Surface.Var Divisor Filter Topology

variable {Ω : Lin} [Tensor Ω] {G : HaarGroup} {U : Set G} {ψ χ γ : Profile G} {θ a c μ η w t : ℝ}

variable [Complete Ω] {P : Type} [MulAction G P] {S : Surface Ω G P} {T : Frame Ω G P}

variable (S) in
structure Small (η : ℝ) (ψ : Profile G) : Prop where
  ne : ψ ≠ 0
  small : tsupport ψ ⊆ S.nhd
  wide : S.bound * ψ.peak ≤ η

theorem Small.pos (h : Small S η ψ) : 0 < η := (mul_pos S.bound_pos (peak_pos.2 h.ne)).trans_le h.wide

variable [IsRich Ω] (v : S.Var) [v.Pointed] {N B : Ω.Sub Unit}

end SteinbergRankThree.Descent.Relations
