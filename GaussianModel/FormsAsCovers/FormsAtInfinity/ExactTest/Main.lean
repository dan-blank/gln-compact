import GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.ClosedFormDecomposition
import GaussianModel.FormsAsCovers.FormsAtInfinity.Norm.Main
import GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.CuspFormDecay
import GaussianModel.FormsAsCovers.FormsAtInfinity.Polarisation.Main
import GaussianModel.FormsAsCovers.FormsAtInfinity.Polarisation.GaussianPlanarChains

noncomputable section

namespace FormsAsCovers.Infinity.Exact
open Filter Topology
open FormsAsCovers.Infinity.Norm (Atlas Setup Line Fibre)
open Grand.Limit (Divisors IsConvex)
open Polar (large Labels congruence)

variable {P : Type} [Divisors P] {Y : Tests.Space P} {n m : ℕ}

structure Cuspidal (N : ℕ) (μ : Bool → Fin n → ℂ) (f : Capelli.Weights n) : Prop where
  character : Capelli.HasCharacter μ f
  fixes : ∀ γ ∈ congruence n N, Newton.Fixes γ f
  decays (a) : ∃ d ht, Newton.IsModerate d ht ∧ (∀ g, 0 < ht g) ∧ Newton.BoundedBy ht f ∧ Thom.Reduces (congruence n N) ht a

end FormsAsCovers.Infinity.Exact
