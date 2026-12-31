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

theorem sup : K.Carries u m X X' → K.Carries u m Y Y' → K.Carries u m (X ⊔ Y) (X' ⊔ Y') := by
  rintro ⟨h, h', Z, rfl, rfl⟩ ⟨_, _, Z', rfl, rfl⟩
  exact ⟨h, h', Z ⊔ Z', Hom.map_sup .., by rw [← Hom.map_sup, ← push_sup, up, times_sup]; rfl⟩

theorem rename {g : Renaming C} (e : l.map g = l) (e' : l'.map g = l') :
    K.Carries u m X Y → K.Carries u (m.map g) (K.rename g X) (K.rename g Y) := by
  rintro ⟨h, h', Z, rfl, rfl⟩
  have a {l : List (Letter C)} (e : l.map g = l) (m : List (Letter C)) : (m ++ l).map g = m.map g ++ l := by rw [List.map_append, e]
  have w {l : List (Letter C)} (e : l.map g = l) (m : List (Letter C)) : word (factor C) (m ++ l) = word (factor C) (m.map g ++ l) :=
    a e m ▸ word_map (U := factor C) (g := g) (fun _ => rfl) _
  have b (m) : behind u m ≍ behind u (m.map g) := by
    have key (A : C) {W W' V V' : C} (p : W = V) (q : W' = V') {e : N ⊗ W ⟶ W'} {e' : N ⊗ V ⟶ V'} (h : e ≍ e') : sw N A W ≫ A ◁ e ≍ sw N A V ≫ A ◁ e' := by
      subst p q h; rfl
    induction m with
    | nil => rfl
    | cons a m h => exact key _ (w e m) (w e' m) h
  have key {W W' V V' : C} (p : W = V) (q : W' = V') {e : N ⊗ W ⟶ W'} {e' : N ⊗ V ⟶ V'} (h : e ≍ e') (Z : SumSubobject W ι) :
      push e' (up N (push (eqToHom p) Z)) = push (eqToHom q) (push e (up N Z)) := by subst p q h; simp
  refine ⟨a e m ▸ h.map g.injective, a e' m ▸ h'.map g.injective, push (eqToHom (w e m)) Z, ?_, ?_⟩
  · rw [rename_φ]; exact K.cast_eq (a e m).symm ..
  · rw [rename_φ, key (w e m) (w e' m) (b m)]; exact K.cast_eq (a e' m).symm ..

end Carries

end GaussianFoundations.Cat.Completion
