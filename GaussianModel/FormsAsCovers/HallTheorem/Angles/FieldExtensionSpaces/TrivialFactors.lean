import GaussianModel.FormsAsCovers.HallTheorem.Angles.Pencil
import GaussianModel.Ramanujan.Field.LengthCategories

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Hall.Angles.Values

open CategoryTheory Limits RamanujanBound
open GaussianFoundations (Site)
open GaussianFoundations.Laurent (OpField OpHom Lies exists_lies)

variable {F : Type} [OpField F] {B C M N : Type*} [Category B] [Category C] [Category M] [Category N] [Abelian M] [Abelian N] {T : C ⥤ M}

variable (F T) in
def HasSpectators : Prop := ∃ ρ : ∀ X, F →+* End (T.obj X), (∀ X Y (f : X ⟶ Y) x, act (ρ X) x ≫ T.map f = T.map f ≫ act (ρ Y) x) ∧
  ∀ X (α : Type) [Finite α] (f : α → (X ⟶ X)) (S : Set Site), S.Countable → ∃ σ : F →+* End (T.obj X),
    (∀ a x, act σ x ≫ T.map (f a) = T.map (f a) ≫ act σ x) ∧ (∀ x, Lies S x → act σ x = act (ρ X) x) ∧ ∀ x, Lies Sᶜ x → ∃ b, act σ x = T.map b

namespace HasSpectators

theorem pre (h : HasSpectators F T) (G : B ⥤ C) [G.Full] : HasSpectators F (G ⋙ T) := by
  obtain ⟨ρ, n, h⟩ := h
  refine ⟨fun X => ρ (G.obj X), fun _ _ f => n _ _ (G.map f), fun X α _ f S c => ?_⟩
  obtain ⟨σ, u, v, w⟩ := h _ α (fun a => G.map (f a)) S c
  exact ⟨σ, u, v, fun x l => G.map_surjective.exists.1 (w x l)⟩

end HasSpectators

section

variable {S : Set Site} {x : F}

theorem exists_copy (c : S.Countable) (l : Lies S x) (e : Site ↪ Site) : ∃ g : Equiv.Perm Site, (∀ s ∈ S, g s = e s) ∧ copyAlong e x = g • x :=
  (GaussianFoundations.Site.exists_extend c e.injective.injOn).imp fun _ h => ⟨h, copyAlong_eq l h⟩

theorem copy_congr (l : Lies S x) {e f : Site ↪ Site} (h : ∀ s ∈ S, e s = f s) : copyAlong e x = copyAlong f x := by
  obtain ⟨T, m, c, l⟩ := l.exists_countable
  obtain ⟨g, k, w⟩ := exists_copy c l e
  rw [w, copyAlong_eq l fun s t => (k s t).trans (h s (m t))]

theorem copy_copy (e f : Site ↪ Site) (x : F) : copyAlong f (copyAlong e x) = copyAlong (e.trans f) x := by
  obtain ⟨S, c, l⟩ := exists_lies x
  obtain ⟨g, h, u⟩ := exists_copy c l e
  obtain ⟨g', k, v⟩ := exists_copy (c.image g) (l.image g) f
  rw [u, v, smul_smul, copyAlong_eq (e := e.trans f) (g := g' * g) l fun s m => (k _ ⟨s, m, rfl⟩).trans (congrArg f (h s m))]

theorem copy_commute (l : Lies S x) {e f : Site ↪ Site} (h : ∀ s ∈ S, ∀ t, e s ≠ f t) (y : F) : Commute (copyAlong e x) (copyAlong f y) := by
  obtain ⟨T, m, c, l⟩ := l.exists_countable
  obtain ⟨g, k, w⟩ := exists_copy c l e
  refine w ▸ ((l.image g).apart (lies_copyAlong f y) (Set.disjoint_iff_forall_ne.2 ?_)).commute
  rintro _ ⟨s, p, rfl⟩ _ ⟨t, rfl⟩
  exact k s p ▸ h s (m p) t

end

end FormsAsCovers.Hall.Angles.Values
