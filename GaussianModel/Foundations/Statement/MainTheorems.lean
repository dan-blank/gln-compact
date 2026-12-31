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

structure IsAnyCode (π : AnyPrimes Z) (τ : Twists F.C π.P) : Prop where
  rank_one : rank F.W = 1
  subbundle (z) : IsSubbundle (F.A z)
  rank_eq (z) : rank (F.A z : F.C) = rank (F.A 1 : F.C)
  continuous : ∀ ε > 0, ∃ δ > 0, ∀ z z', dist z z' < δ → distance (F.A z) (F.A z') < ε
  height_le : ∃ c, ∀ z, Statement.height (F.A z) ≤ c * Z.exp z
  congruent : ∀ ε > 0, ∃ h > 0, ∀ᶠ p in cofinite, ∀ z, τ.distance p (h * Z.exp z * Z.pos (π.cls p)) (F.A (z * π.cls p)) (F.A z) ≤ ε
  le_height : ∃ c > 0, ∀ z X, IsSubbundle X → distance X (F.A z) < c → c * Z.exp z ≤ Statement.height X

abbrev copies : ConstSeq fun _ => F.C := ⟨fun _ => F.W, fun _ => F.constant, _, .of_forall fun _ => le_rfl⟩

structure RescaledLimit where
  ξ : ℕ → ℝ
  Λ : LimitCategory (fun _ => F.C) ξ
  constant : IsConstant (Λ.strict.obj F.copies)
  A : Z → Subobject (Λ.strict.obj F.copies)
  subbundle (z) : IsSubbundle (A z)
  to_A (z) : Λ.HasSubobjectLimit (fun n => F.A (z * Z.real (ξ n))) (A z)

abbrev RescaledLimit.family {F : Family Z} (G : F.RescaledLimit) : Family Z := { C := G.Λ.D, W := _, constant := G.constant, A := G.A }

end Family

end GaussianFoundations.Cat
