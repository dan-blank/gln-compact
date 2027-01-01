import GaussianModel.Foundations.Defs.GeneralCode
import GaussianModel.Foundations.CodesAndCurves.Main

noncomputable section
namespace GaussianFoundations
open Filter Topology Probe RiemannRochFamily
variable {Z : Flow} {L L' : Lin} [World L] [World L']

variable {π : AnyPrimes Z}

structure Probe.Like (A₀ : Z → L.Sub Unit) (C a : ℝ) (A : Z → L'.Sub Unit) : Prop where
  ht_le (z) : Bdl (A z) ∧ ht (A z) ≤ C * Z.exp z
  rk_eq (z) : rk (A z) = rk (A₀ 1)
  dist_le {z z' ε} : (∀ u, dist (A₀ (z * u)) (A₀ (z' * u)) ≤ ε) → dist (A z) (A z') ≤ ε
  le_ht (z X) : Bdl X → (a - dist X (A z)) * Z.exp z ≤ ht X

end GaussianFoundations
