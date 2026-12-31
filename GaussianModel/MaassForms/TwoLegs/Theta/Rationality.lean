import GaussianModel.MaassForms.TwoLegs.Theta.Values
import GaussianModel.MaassForms.TwoLegs.Theta.Algebraicity

noncomputable section
namespace Maass.Legs
open GaussianFoundations GaussianFoundations.Galois Filter Topology Finset Line Adelic
open GaussianFoundations.Integers (Cover)

theorem IsFormula.comp {ι κ : Type} {Ω : Lin} {Φ : (ι → Ω.Sub Unit) → Ω.Sub Unit} (h : IsFormula Φ) (f : ι → κ) :
    IsFormula fun A : κ → _ => Φ fun i => A (f i) := by
  induction h with
  | const Y => exact .const Y
  | var i => exact .var _
  | inf _ _ a b => exact a.inf b
  | sup _ _ a b => exact a.sup b

end Maass.Legs
