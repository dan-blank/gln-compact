import GaussianModel.Foundations.Categories.FirstLimit.Basic
import GaussianModel.Foundations.Categories.RescaledCodes.BoundedColength

noncomputable section
namespace GaussianFoundations.Cat.LimitCategory
open CategoryTheory Limits MonoidalCategory Filter Topology Function Statement Bridge
variable {C : ℕ → Type} [∀ n, SmallCategory (C n)] [∀ n, Abelian (C n)] [∀ n, MonoidalCategory (C n)] [∀ n, SymmetricCategory (C n)]
  [∀ n, Numbers (C n)] [∀ n, Statement.Rules (C n)] {ξ : ℕ → ℝ} (Λ : LimitCategory C ξ) {P Q : Type} (τ : ∀ n, Twists (C n) P)

variable {Λ τ}

variable {F : TameSeq C ξ} {X X' : ∀ n, Subobject (F.obj n)} {Y Y' : Subobject (Λ.lim.obj F)}

variable (Λ X Y) in
structure SubTo : Prop where
  terms (n) : IsSubbundle (X n)
  subbundle : IsSubbundle Y
  lim : Λ.HasSubobjectLimit X Y

end GaussianFoundations.Cat.LimitCategory
