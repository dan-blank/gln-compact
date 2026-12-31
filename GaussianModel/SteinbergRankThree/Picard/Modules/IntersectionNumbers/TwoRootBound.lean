import GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.TwoRootBound.StableHull

namespace SteinbergRankThree.Picard.Modules

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hodge Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var}

namespace Lower

variable {u : ℕ → ℝ} {β ψ : Profile G}

noncomputable abbrev size (p : Pair v u β) (r : ℕ → Root Ω G P) (n : ℕ) : ℝ := (p.T n).unit * u n ^ 2 * ((p.T' n).unit * u n ^ 2) * (r n).unit

variable [IsRich Ω] [v.Pointed] {𝓕 : Family v.variety} (p : Pair v 𝓕.unit β) {R R' : ℕ → Frame Ω G P} {γ γ' : ℕ → Profile G} {s : Flat.IsStem 𝓕 R γ}
  {s' : Flat.IsStem 𝓕 R' γ'} {X Y L L' : ℕ → Sys Ω} {b b' : ℕ → Sys Ω × ℝ} (r : Flat.Rooted s Y b) (r' : Flat.Rooted s' X b') {F : ℕ → Set Site} {K : Set G}
  {c c' ε : ℝ}

variable (four : ∀ n, Four (p.T n) (p.T' n) (r.root n).sites (r'.root n).sites)
  (f : ∀ n, Fibre v (p.T n) (p.T' n) (𝓕.unit n • β) (𝓕.unit n • ψ) (r'.root n) (r.root n).sites)
include four

end Lower

end SteinbergRankThree.Picard.Modules
