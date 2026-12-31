import GaussianModel.Foundations.CategoriesAndStructures.CategoryOfStructure.Axioms
import GaussianModel.Foundations.CategoriesAndStructures.Defs
import GaussianModel.Foundations.CategoriesAndStructures.Ideals
import GaussianModel.Foundations.Sheaves.Reduction.TorsionSheaves

noncomputable section
namespace GaussianFoundations.Converse
open CategoryTheory Limits MonoidalCategory Statement Sheaf
variable {L : Lin} [World L] [Sheaves L] {s t : Shape} {P : Type} {V V' : L.Div}

def subIso : Subobject (free L s) ≃o Fam L s :=
  RelIso.ofSurjective (OrderEmbedding.ofMapLEIff sub fun _ _ => sub_le_iff) fun _ => exists_subobject (E := free L s) bot_le le_top

def subobject (X : Fam L s) : Subobject (free L s) := subIso.symm X

@[simp] theorem sub_subobject (X : Fam L s) : sub (subobject X) = X := subIso.apply_symm_apply X
variable {b : Block} {X Y : Subobject (free L .block)} {A B : L.Sub Unit}

end GaussianFoundations.Converse
