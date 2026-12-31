import GaussianModel.Ramanujan.Field.Spaces.Functor
import GaussianModel.QuaternionForms.Rings.TensorPowers
import GaussianModel.Foundations.Nullstellensatz.CocycleCorrection.ImitationSpace

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Language.Model
open CategoryTheory Limits RamanujanBound GaussianFoundations GaussianFoundations.Laurent Filter Finset
attribute [local instance] Abelian.hasFiniteBiproducts

variable (R : Type) [OpField R] (A : Type*) [Category A] [Abelian A]

def remote : Filter R where
  sets := {s | ∃ T : Set Site, T.Countable ∧ ∀ c, Lies Tᶜ c → c ∈ s}
  univ_sets := ⟨∅, by simp⟩
  sets_of_superset := fun ⟨T, c, h⟩ l => ⟨T, c, fun x m => l (h x m)⟩
  inter_sets := fun ⟨_, c, h⟩ ⟨_, d, k⟩ => ⟨_, c.union d, fun x l => ⟨h x (l.mono (by simp)), k x (l.mono (by simp))⟩⟩

structure Whole [Length A] where
  W : A
  op : R →+* End W
  onto : Function.Surjective op
  one : len W = 1
  retract {X Y : A} : len X ≤ len Y → ∃ (i : X ⟶ Y) (p : Y ⟶ X), i ≫ p = 𝟙 X

variable {R A} {W X Y Z : A} {𝔅 : Type}

def CommutesWithRemote (σ : R → (X ⟶ X)) (τ : R → (Y ⟶ Y)) (f : X ⟶ Y) : Prop := ∀ᶠ c in remote R, σ c ≫ f = f ≫ τ c

omit [Abelian A] in
theorem CommutesWithRemote.comp {σ τ} {ρ : R → (Z ⟶ Z)} {f : X ⟶ Y} {g} (a : CommutesWithRemote σ τ f) (b : CommutesWithRemote τ ρ g) : CommutesWithRemote σ ρ (f ≫ g) :=
  (a.and b).mono fun _ h => by rw [reassoc_of% h.1, h.2, Category.assoc]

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

namespace Whole
variable [Length A] (F : Whole R A)

theorem injective : Function.Injective F.op := (injective_iff_map_eq_zero _).2 fun a z => by
  have := rank_action F.op a
  rw [z] at this
  simpa [F.one] using (rank_zero.symm.trans this).symm

end Whole
end FormsAsCovers.Language.Model
