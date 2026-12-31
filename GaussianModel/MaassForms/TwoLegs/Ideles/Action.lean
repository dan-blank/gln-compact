import GaussianModel.MaassForms.TwoLegs.Ideles.Defs
import GaussianModel.MaassForms.Adelic.Matrix

namespace Maass.Legs
open GaussianFoundations Line Adelic Topology
variable {ℓ : ℕ} [Fact ℓ.Prime] {E : Type} [NormedField E] (Q : Quadratic ℓ E) {Z : Flow}

def SplitsAt (p : ℕ) : Prop := ∃ r s : ZMod p, r ≠ s ∧ r + s = Q.tr ∧ r * s = Q.nm

end Maass.Legs
