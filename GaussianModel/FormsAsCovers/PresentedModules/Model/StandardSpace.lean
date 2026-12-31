import GaussianModel.Ramanujan.Field.Spaces.Functor
import GaussianModel.QuaternionForms.Rings.TensorPowers
import GaussianModel.Foundations.Nullstellensatz.CocycleCorrection.ImitationSpace

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Language.Model
open CategoryTheory Limits RamanujanBound GaussianFoundations GaussianFoundations.Laurent Filter Finset
attribute [local instance] Abelian.hasFiniteBiproducts

variable (R : Type) [OpField R] (A : Type*) [Category A] [Abelian A]

structure Whole [Length A] where
  W : A
  op : R →+* End W
  onto : Function.Surjective op
  one : len W = 1
  retract {X Y : A} : len X ≤ len Y → ∃ (i : X ⟶ Y) (p : Y ⟶ X), i ≫ p = 𝟙 X

variable {R A} {W X Y Z : A} {𝔅 : Type}

structure Product (op : R → (W ⟶ W)) (σ : R → (X ⟶ X)) (x : 𝔅 → (X ⟶ X)) where
  n : ℕ
  u : Fin n → (X ⟶ W)
  v : Fin n → (W ⟶ X)
  (S T : Set Site)
  countable : (S ∪ T).Countable
  disjoint : Disjoint S T
  total : ∑ j, u j ≫ v j = 𝟙 X
  corner (i j) : ∃ e, Lies T e ∧ v i ≫ u j = op e
  y : 𝔅 → R
  lies (b) : Lies S (y b)
  acts (b j) : x b ≫ u j = u j ≫ op (y b)
  spectator {c} : Lies (S ∪ T)ᶜ c → ∀ j, σ c ≫ u j = u j ≫ op c

end FormsAsCovers.Language.Model
