import GaussianModel.FormsAsCovers.HallTheorem.Angles.FreeComplexes.CastelnuovoMumfordPresentation

noncomputable section

namespace FormsAsCovers.Hall.Angles.Free

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large

attribute [local instance] Abelian.hasFiniteBiproducts

variable {V G : Type} [Fintype V] [DecidableEq V] [AddCommGroup G] [DecidableEq G] [PartialOrder G] [IsOrderedAddMonoid G] {ω : V → G}
  [GradedRing (Deg ω)] [Height ω] {r : ℕ} {𝔸 : Axes (Deg ω) r} {R : Type} [Ring R] [BigLength R] {a b d : G}
  [Cells 𝔸] {ι κ : Type} [Fintype ι] [Fintype κ] {x : ι → MvPolynomial V ℤ} {Y : 𝔸.Mod R} {W T : Val R}

abbrev compHom {A B C : Pencil ι (Val R)} (u : A.Hom B) (v : B.Hom C) : A.Hom C :=
  ⟨u.src ≫ v.src, u.tgt ≫ v.tgt, fun i => by simp [reassoc_of% u.comm i, v.comm]⟩

variable (𝔸 d x κ) [LocallyFiniteOrder G] [Spans 𝔸 x]

theorem exists_hom : ∃ C : ℕ, ∀ (R : Type) [Ring R] [BigLength R] [Split R] (A : Pencil ι (Val R)) (Y) (f : _ ⟶ Y), lin 𝔸 d x A ≫ f = 0 →
    ∃ (B : _) (u : A.Hom B), B.size ≤ C * (A.size + ‖Y‖) ∧ ∀ F, IsGood d F → Pencil.gain (corank d x F) B u.tgt = F.r f := by
  obtain ⟨C, h⟩ := exists_connective 𝔸 d
  obtain ⟨D, k⟩ := exists_presents 𝔸 d x
  refine ⟨D * (C + 1), fun R _ _ _ A Y f z => ?_⟩
  obtain ⟨Z, e, i, c, l⟩ := h R Y
  obtain ⟨B, u, p, q, w, m⟩ := k R A Z (f ≫ e) c (by simp [reassoc_of% z])
  refine ⟨B, u, ?_, fun F g => by rw [q.gain g, w, F.comp_inj _ (i.inj g)]⟩
  grw [m, l]
  push_cast
  rw [mul_assoc]
  gcongr
  linarith [mul_nonneg C.cast_nonneg (size_nonneg A), FinPart.norm_nonneg Y]

end FormsAsCovers.Hall.Angles.Free
