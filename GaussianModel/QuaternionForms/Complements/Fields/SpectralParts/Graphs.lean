import GaussianModel.QuaternionForms.Complements.Fields.SpectralParts.LatticeSummands

noncomputable section
namespace QuaternionForms.Text.Parts
open GaussianFoundations.Laurent Set Function Filter Topology
open scoped ENNReal Pointwise

variable {E : Type} [VField E] {x q γ G G' H X : E} {ε t : ℝ} {L : ℕ → Lat E} {n : ℕ → ℕ} {s : ℕ → ℝ} {e F : ℕ → E}

structure Chain (L : ℕ → Lat E) : Prop where
  mono : Monotone L
  one : 1 ∈ L 0
  basis (n : ℕ) : ∃ m, L n = lat m

def escapingRank (L : ℕ → Lat E) : ℝ := ⨅ s : ℝ, ⨆ n, rkAt (L n) s

structure Runs (L : ℕ → Lat E) (n : ℕ → ℕ) (s : ℕ → ℝ) (e : ℕ → E) : Prop where
  summand (k) : IsSummand (L (n k)) (s k) (e k)
  level : Tendsto s atTop atTop
  rank : Tendsto (‖e ·‖) atTop (𝓝 (escapingRank L))

end QuaternionForms.Text.Parts
