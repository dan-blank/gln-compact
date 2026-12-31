import GaussianModel.SteinbergRankThree.Frames.Degrees.RadiusExcess
import GaussianModel.SteinbergRankThree.Frames.Degrees.Relations

noncomputable section

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Hodge

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var}
  {𝓢 : v.JetSlopeBounds} {T : Frame Ω G P} {ψ α : Profile G} {X : Sys Ω} {N A C K : Ω.Sub Unit} {R : Set Site} {d δ u l κ : ℝ}

theorem JetSlopeBounds.Carries.move (c : 𝓢.Carries T ψ) (g) : 𝓢.Carries (T.move g) ψ := ⟨𝓢.move_mem c.mem g, c.ne_zero, c.small, c.wide⟩

variable [v.Pointed]

end SteinbergRankThree.Surface.Var
