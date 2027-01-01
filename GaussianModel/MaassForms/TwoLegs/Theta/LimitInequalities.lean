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

end Maass.Legs.Theta
