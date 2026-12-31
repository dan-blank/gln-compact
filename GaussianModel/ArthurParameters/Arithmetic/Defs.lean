import GaussianModel.ArthurParameters.Arithmetic.Translations
import GaussianModel.ArthurParameters.Arithmetic.LatticePair

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Chevalley
open GaussianFoundations.Ideles Arithmetic
variable {ι n E : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Field E] [NumberField E] {C : Cartan ι} (G : Chevalley C n) (v : Place E)

abbrev translations {Γ} (le : Γ ≤ G.points (v.adicCompletion E)) : MulAction Γ (G.Space E) := .compHom _ ((G.place v).comp (Subgroup.inclusion le))

end ArthurParameters.Chevalley
