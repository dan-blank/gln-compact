import GaussianModel.Foundations.Categories.Frames.Charts
import GaussianModel.Foundations.Categories.Completion.Basic
import GaussianModel.Foundations.Limit.Slopes

noncomputable section
namespace GaussianFoundations.Cat.Frames
open CategoryTheory MonoidalCategory Statement Bridge
variable {C : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Statement.Rules C] {L : Lin} [World L]
  (K : Completion C L) {κ : Type} [Finite κ] {V : C} {N : Set Site} {l t n : List (Letter C)} {a : Letter C}

theorem join_side {j} (k : Join (factor C) l t n j) (h h') (e : V ⟶ word _ l) (X : SumSubobject V κ) :
    K.φ n h (push (e ▷ _ ≫ j) (push (β_ _ _).hom (up _ X))) = K.φ l h' (push e X) := by
  obtain ⟨_, _, k', r⟩ := K.join_left l t
  obtain rfl := k.eq.trans k'.eq.symm
  obtain ⟨A, f, -, rfl⟩ := exists_im X
  simp only [up_im, push_im, ← r h, k.unique k']; congr 1; exact im_eq_im (β_ _ A).hom (by simp)

variable (N n) in
inductive Over : Chart L (V ⊗ word (factor C) t) → Prop
  | mk {l j} (e : V ⟶ word (factor C) l) [IsIso e] [IsIso j] (h) : Join (factor C) l t n j → (∀ a ∈ l, a.1 ∉ N) → Over ((K.φ n h).pull (e ▷ _ ≫ j))

namespace Over
variable {K} {c : Chart L (V ⊗ word (factor C) t)} (o : Over K N n c)
include o

theorem on (X : SumSubobject V κ) : On (Colimit.sites n \ N) (c (push (β_ _ _).hom (up _ X))) := by
  obtain ⟨e, h, j, k⟩ := o
  rw [Chart.pull_apply, join_side K j h (j.eq ▸ h).of_append_left]
  exact K.has_on ⟨_, _, rfl⟩ fun a m => ⟨⟨a, by simp [j.eq, m], rfl⟩, k a m⟩

end Over
end GaussianFoundations.Cat.Frames
