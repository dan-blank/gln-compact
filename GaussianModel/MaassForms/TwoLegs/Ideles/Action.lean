import GaussianModel.MaassForms.TwoLegs.Ideles.Defs
import GaussianModel.MaassForms.Adelic.Matrix

namespace Maass.Legs
open GaussianFoundations Line Adelic Topology
variable {ℓ : ℕ} [Fact ℓ.Prime] {E : Type} [NormedField E] (Q : Quadratic ℓ E) {Z : Flow}

def SplitsAt (p : ℕ) : Prop := ∃ r s : ZMod p, r ≠ s ∧ r + s = Q.tr ∧ r * s = Q.nm

variable (ℓ Z) in
structure Cyclotomic where
  χ : Z →ₜ* (Af ℓ)ˣ
  norm_eq (z p) : ‖ev p (χ z).1‖ = 1
  real (s) : χ (Z.real s) = 1

end Maass.Legs
