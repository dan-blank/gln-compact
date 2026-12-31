import GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.RiemannRoch02
import GaussianModel.MaassForms.Factor.Basic

namespace SteinbergRankThree.Picard.Modules

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hodge Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var}
  {u : ℕ → ℝ} {𝓛 : LeafFamily v} {β : Profile G} {p : Pair v u β} {X : ℕ → Ω.Sub Unit} {r r' : ℕ → Root Ω G P} {Q Q' : ℕ → Set Site}

namespace Pair

variable (𝓛 p X r' Q') in
def Tests : Prop := ∃ Y κ, NetsExactOnTests u 𝓛 β p.T Y κ ∧ (∀ n, (Y n).sites ⊆ p.R n ∪ Q' n) ∧
  ∀ᶠ n in hyperfilter ℕ, ∀ r : ℕ → Root Ω G P, (Y n).count (u n • β) (r n) / κ n = p.rank X r r' n

end Pair

end SteinbergRankThree.Picard.Modules
