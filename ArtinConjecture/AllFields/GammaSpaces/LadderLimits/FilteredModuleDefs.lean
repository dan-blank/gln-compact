import ArtinConjecture.AllFields.GammaSpaces.LadderLimits.Defs
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Lim
open CategoryTheory

structure FilteredModuleOverAlgebra (W Λ : Type) [CommRing W] [CommGroup Λ] where
  (A E : Type)
  [ring : CommRing A]
  [grp : AddCommGroup E]
  [mod : Module A E]
  ev : MonoidAlgebra W Λ →+* A
  F : ℕ →o Submodule A E
attribute [instance] FilteredModuleOverAlgebra.ring FilteredModuleOverAlgebra.grp FilteredModuleOverAlgebra.mod

end ArtinAllFields.GammaSpaceModel.Lim
