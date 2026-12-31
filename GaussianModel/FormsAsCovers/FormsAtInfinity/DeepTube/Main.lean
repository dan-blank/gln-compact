import GaussianModel.FormsAsCovers.FormsAtInfinity.DeepTube.SmallPatchTube
import GaussianModel.FormsAsCovers.FormsAtInfinity.DeepTube.EquationAtInfinity
import GaussianModel.FormsAsCovers.FormsAtInfinity.DeepTube.PatchDivisor

namespace FormsAsCovers.Infinity.Deep

open Grand Grand.Limit Tests.Flat FormsAsCovers.Tube FormsAsCovers.Near Set Filter Topology Real
open Patch (InPatch Complexify Represents rho)

variable {n k : ℕ} {P Q : Type} [Divisors P] {c : P → Chain n} (K : Complexify n k) (t l : Fin k → Fin n → ℤ)

inductive OnTube (c : Chain n) (ε κ E W : ℝ) (edge : Prop) : Prop
  | sharp {g : Label n} : c.z = 0 → dist g std ≤ ε → Stays (seen c g) → E ≤ duration (seen c g) →
    (∃ i, age (seen c g) (t i) = 0) → (∃ i, age (seen c g).mirror (l i) = 0) →
    (edge → ∀ j, age (seen c g) (t j) + age (seen c g).mirror (l j) < W →
      ∃ i ≠ j, age (seen c g) (t i) + age (seen c g).mirror (l i) ≤ age (seen c g) (t j) + age (seen c g).mirror (l j)) → OnTube c ε κ E W edge
  | blurred {b : BlurredBall n n} {x : Point k} : InPatch c ε b → Represents K b.toBallForms x → E ≤ c.z * -log (rho b) →
    (edge → κ⁻¹ * c.z < W → ‖yAt x‖ ≤ rho b * exp (-((1 + κ) * (W / c.z)))) → OnTube c ε κ E W edge

variable {K t l}

end FormsAsCovers.Infinity.Deep
