import GaussianModel.Foundations.Statement.Sections
import GaussianModel.Foundations.CategoriesAndStructures.Defs
import GaussianModel.Foundations.Defs.GeneralCode

noncomputable section
namespace GaussianFoundations.Cat
open CategoryTheory Filter Topology Statement
variable {Z : Flow}

structure Family (Z : Flow) where
  C : Type
  [category : SmallCategory C]
  [abelian : Abelian C]
  [monoidal : MonoidalCategory C]
  [symmetric : SymmetricCategory C]
  [numbers : Numbers C]
  [rules : Statement.Rules C]
  W : C
  constant : IsConstant W
  A : Z → Subobject W

namespace Family
attribute [instance] category abelian monoidal symmetric numbers rules
variable (F : Family Z)

abbrev copies : ConstSeq fun _ => F.C := ⟨fun _ => F.W, fun _ => F.constant, _, .of_forall fun _ => le_rfl⟩

end Family

end GaussianFoundations.Cat
