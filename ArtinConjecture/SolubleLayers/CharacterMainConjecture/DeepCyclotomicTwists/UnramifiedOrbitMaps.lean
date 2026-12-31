import ArtinConjecture.SolubleLayers.CharacterMainConjecture.DeepCyclotomicTwists.TwistedMeans
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Periods.ExponentialComparison
noncomputable section
namespace ArtinSoluble.C.Deep
open Filter Topology IsUltrametricDist PadicHodge.G P.DeRhamPeriods₂
open PadicHodge hiding io
open scoped Nat
variable {p : ℕ} [hp : Fact p.Prime] {H V : Subgroup (Γ p)} {n : ℕ} {θ : Γ p → (Qp p)ˣ}
open Polynomial (nthRootsFinset mem_nthRootsFinset)

structure IsPure (n : ℕ) (θ : Γ p →* Qp p) : Prop where
  ker : ∀ g ∈ CyclotomicLevelSubgroup₂ p n, θ g = 1
  fix : ∀ᶠ γ : Γ p in 𝓝 1, θ γ = 1 ∧ ∀ g, γ (θ g) = θ g

end ArtinSoluble.C.Deep
