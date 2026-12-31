import GaussianModel.SteinbergRankThree.Picard.Modules.Flat.Roots
import GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.SingleFactor.Radius

namespace SteinbergRankThree.Picard.Modules

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hodge Family Filter Topology Numbers Flat

variable {Ω : Lin} [Tensor Ω] [Complete Ω]

variable {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {β ψ : Profile G}

noncomputable def Root.single (r : Root Ω G P) (T : Frame Ω G P) (u : ℝ) (β : Profile G) : ℝ :=
  exc (T.space ⊓ r.source) (r.rootRelations T (u • β)) / (β.area * (T.unit * u ^ 2 * r.unit))

variable [IsRich Ω] {v : S.Var} [v.Pointed] {𝓕 : Family v.variety} {R T : ℕ → Frame Ω G P} {γ : ℕ → Profile G} {s : IsStem 𝓕 R γ}
  {L L' Y Z : ℕ → Sys Ω} {p : ℕ → Sys Ω × ℝ} {w c ρ : ℝ} (r : Rooted s Y p) (cell : IsCell S β) (one : 1 ≤ w) (m : ∀ n, T n ∈ v.frames)
  (t : ∀ᶠ n in 𝓕.𝒰, (T n).width = w * 𝓕.unit n) (d : ∀ n, Disjoint (r.root n).sites (T n).sites)
  (lim : Tendsto (fun n => (r.root n).single (T n) (𝓕.unit n) β) 𝓕.𝒰 (𝓝 c))
include cell one m t d lim

end SteinbergRankThree.Picard.Modules
