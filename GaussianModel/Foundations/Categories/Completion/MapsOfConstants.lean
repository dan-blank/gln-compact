import GaussianModel.Foundations.Categories.Completion.Basic

noncomputable section
namespace GaussianFoundations.Cat.Completion
open CategoryTheory MonoidalCategory Function Statement Bridge Lin.Sub
variable {C : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Statement.Rules C] {L : Lin} [World L]
  {ι κ : Type} [Finite ι] [Finite κ] {X X' Y Y' : L.Sub ι} {N W W' : C} {l l' m m' : List (Letter C)}

variable (K : Completion C L) (u : N ⊗ word (factor C) l ⟶ word (factor C) l')

def behind : ∀ m, N ⊗ word (factor C) (m ++ l) ⟶ word (factor C) (m ++ l')
  | [] => u
  | a :: m => sw N (factor C a) _ ≫ factor C a ◁ behind m

theorem behind_perm (p : m.Perm m') : ∃ f f', Canon (factor C) (m ++ l) (m' ++ l) f ∧ Canon (factor C) (m ++ l') (m' ++ l') f' ∧
    N ◁ f ≫ behind u m' = behind u m ≫ f' := by
  induction p with
  | nil => exact ⟨_, _, .refl _, .refl _, by simp⟩
  | cons a _ h =>
    obtain ⟨f, f', c, c', e⟩ := h
    refine ⟨_, _, c.cons a, c'.cons a, ?_⟩
    change N ◁ factor C a ◁ f ≫ sw _ _ _ ≫ _ = (sw _ _ _ ≫ _) ≫ factor C a ◁ f'
    rw [whiskerLeft_comp_tensorSwap_assoc, ← whiskerLeft_comp, e]; simp
  | swap a b m =>
    refine ⟨_, _, .swap b a _, .swap b a _, ?_⟩
    have key (A B : C) {W W' : C} (e : N ⊗ W ⟶ W') :
        N ◁ sw B A W ≫ sw N A _ ≫ A ◁ (sw N B W ≫ B ◁ e) = (sw N B _ ≫ B ◁ (sw N A W ≫ A ◁ e)) ≫ sw B A W' := by
      simp [reassoc_of% tensorSwap_braid_relation, whiskerLeft_comp_tensorSwap]
    exact key ..
  | trans _ _ h k =>
    obtain ⟨⟨f, f', c, c', e⟩, g, g', d, d', e'⟩ := And.intro h k
    exact ⟨_, _, c.trans d, c'.trans d', by simp [e', reassoc_of% e]⟩

def Carries (m : List (Letter C)) (X Y : L.Sub ι) : Prop := ∃ h h' Z, K.φ (m ++ l) h Z = X ∧ K.φ (m ++ l') h' (push (behind u m) (up N Z)) = Y

namespace Carries
variable {K u}

theorem of_perm (p : m.Perm m') : K.Carries u m X Y → K.Carries u m' X Y := by
  rintro ⟨h, h', Z, rfl, rfl⟩
  obtain ⟨f, f', c, c', e⟩ := behind_perm u p
  exact ⟨c.perm.nodup h, c'.perm.nodup h', _, K.canon _ h Z c, by rw [up_push, push_push, e, ← push_push, K.canon _ h' _ c']⟩

theorem mono (c : K.Carries u m X Y) (h : (m' ++ l).Nodup) (h' : (m' ++ l').Nodup) (sub : m ⊆ m') : K.Carries u m' X Y := by
  obtain ⟨s, p⟩ := exists_append c.1.of_append_left sub
  replace h := (p.append_right _).symm.nodup h
  replace h' := (p.append_right _).symm.nodup h'
  refine .of_perm p ?_
  clear p
  induction s with
  | nil => exact c
  | cons a s ih =>
    obtain ⟨k, k', Z, rfl, rfl⟩ := ih h.of_cons h'.of_cons
    refine ⟨h, h', _, K.cons h k Z, .trans (congrArg (K.φ _ h' ·) ?_) (K.cons h' k' _)⟩
    exact (push_push ..).symm.trans ((congrArg _ (push_sw_up_up Z)).trans (up_push ..).symm)

theorem map (f : Mat ι κ) : K.Carries u m X Y → K.Carries u m (X.map f) (Y.map f) := by
  rintro ⟨h, h', Z, rfl, rfl⟩
  refine ⟨h, h', Z.map f, Hom.map_map .., ?_⟩
  rw [up_map, ← Hom.map_map]; congr 1; ext; simp [mem_push, funext (f.app_natural (el (behind u m)) _)]

end Carries

end GaussianFoundations.Cat.Completion
