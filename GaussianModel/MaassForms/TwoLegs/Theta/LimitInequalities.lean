import GaussianModel.MaassForms.TwoLegs.ExactSolutions.Defs
import GaussianModel.MaassForms.Line.Interpolation.CellLists
import GaussianModel.MaassForms.RichFields.SiteRelations
import GaussianModel.MaassForms.RichFields.Ultraproduct
import GaussianModel.MaassForms.RichFields.Point

noncomputable section
namespace Maass.Legs.Theta
open GaussianFoundations GaussianFoundations.Galois Filter Topology Finset

variable {τ : Scale} {F : Type} [Field F] [NumberField F] {L k : Lin} [World L] [Tensor k] {𝓜 : Matrices τ F Adic.Admissible L} {𝒱 : Ultrafilter ℕ}
  (hat : Point (FieldUltrapower 𝒱 L) k) {A B : ℕ → L.Sub Unit} {R W : Set Site}

def red (A : ℕ → L.Sub Unit) : k.Sub Unit := hat (ulim 𝒱 A)

variable {hat}

variable (hat) (E : ExactLine 𝓜) {P : ℕ → Polys 𝓜} {X : ℕ → Marked F L} {s w M c : ℝ} (sub : ∀ m, (P m).sites ⊆ W)
include E sub

end Maass.Legs.Theta
