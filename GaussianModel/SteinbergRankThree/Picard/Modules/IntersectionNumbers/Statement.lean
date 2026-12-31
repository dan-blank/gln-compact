import GaussianModel.SteinbergRankThree.Picard.Modules.LimitTerms
import GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.RiemannRoch02
import GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.Volumes

namespace SteinbergRankThree.Picard.Modules

open GaussianFoundations Maass Hodge Surface.Var Filter Topology

noncomputable section

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} {u : ℕ → ℝ} {β : Profile G}

namespace Pair

variable (p : Pair v u β)

abbrev diagonal (ψ : Profile G) (n : ℕ) : Ω.Sub Unit := (p.T n).D (p.T' n) (u n • ψ)

def Full (good : Set G → Profile G → Prop) (f : G → ℝ) (r r' : ℕ → Root Ω G P) : Prop := ∀ V ψ c, IsCompact V → good V ψ → 0 ≤ c → (∀ g ∈ V, c ≤ f g) →
  ∀ c' < c, ∀ᶠ n in hyperfilter ℕ, c' * ψ.area ≤ p.corank (p.diagonal ψ) r r' n

end Pair

variable [IsRich Ω] [v.Pointed]

def mixed (y : v.variety.Cl) (a b : ℕ) : v.variety.Cl := (a : ℝ) • ((2 : ℝ)⁻¹ • v.H + y) + (b : ℝ) • ((2 : ℝ)⁻¹ • v.H - y)

structure Small (y : v.variety.Cl) : Prop where
  prim : v.H ⬝ y = 0
  add : Variety.Nef ((2 : ℝ)⁻¹ • v.H + y)
  sub : Variety.Nef ((2 : ℝ)⁻¹ • v.H - y)

end

end SteinbergRankThree.Picard.Modules
