import AnabelianGeometry.Foundations.AutomorphicForms.ModularFunctions.FourierExpansions

open NumberField Complex

set_option linter.unusedVariables false

namespace PadicSections.G.HilbertQuasimodularForms

noncomputable section

def dual {F : Type} [Field F] [NumberField F] (𝔞 : Ideal (𝓞 F)) : Set F :=
  {ξ | ∀ x ∈ 𝔞, ∃ n : ℤ, Algebra.trace ℚ F (ξ * (x : F)) = n}

end

end PadicSections.G.HilbertQuasimodularForms
