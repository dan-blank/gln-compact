import AnabelianGeometry.Foundations.AutomorphicForms.ModularFunctions.BasicDefinitions
import AnabelianGeometry.Foundations.AutomorphicForms.ModularFunctions.FiniteIndex

open NumberField

namespace PadicSections.G.HilbertQuasimodularForms

noncomputable section

def nn {F : Type} [Field F] [NumberField F] {s : ℕ} (x : Fin s → 𝓞 F) : 𝓞 F := ∑ i, x i ^ 2

end

end PadicSections.G.HilbertQuasimodularForms
