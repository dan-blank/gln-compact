import GaussianModel.SteinbergRankThree.Frames.Degrees.SingleScaleInequalities
import GaussianModel.SteinbergRankThree.Frames.Degrees.Radius
import GaussianModel.SteinbergRankThree.Frames.Inclusions.Basic

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Hodge

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {k F : SubField Ω} {X Y M : Sys Ω} {e ε Λ Λ' : ℝ}

namespace Surface.Var
variable [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} {T L : Frame Ω G P} {E α : Profile G} {r x κ : ℝ}

namespace JetSlopeBounds
variable (𝓢 : v.JetSlopeBounds)

structure Carries (T : Frame Ω G P) (E : Profile G) : Prop where
  mem : T ∈ 𝓢.frames
  ne_zero : E ≠ 0
  small : tsupport E ⊆ 𝓢.V
  wide : 𝓢.C * E.peak ≤ T.width

variable {𝓢}

namespace Carries

theorem fits (c : 𝓢.Carries T E) : S.Fits T E :=
  ⟨v.subset (𝓢.subset c.mem), c.small.trans 𝓢.V_subset, (mul_le_mul_of_nonneg_right 𝓢.bound_le E.peak_nonneg).trans c.wide⟩

theorem «over» (c : 𝓢.Carries T E) : (v.pad T E).Over v.const v.field := v.over_pad (𝓢.subset c.mem) c.fits c.ne_zero

end Carries

variable [v.Pointed]

end JetSlopeBounds
end Surface.Var
end SteinbergRankThree
