module
public import AbcConjecture.Foundations.WittJets.Definitions.LimitStructures
public import AbcConjecture.Foundations.WittJets.WittPolynomials.Defs

@[expose] public section

noncomputable section
namespace AbcFoundations.WittJets

def relativeFinrank {K V : Type} [Field K] [AddCommGroup V] [Module K V] (A B : Submodule K V) : ℝ :=
  (Module.finrank K ↥(A ⊔ B) : ℝ) - Module.finrank K B

end AbcFoundations.WittJets
