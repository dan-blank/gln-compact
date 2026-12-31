import GaussianModel.FormsAsCovers.HallTheorem.Angles.FreeComplexes.CastelnuovoMumfordPresentation

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Hall.Angles.Free

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large MvPolynomial

variable {V G : Type} [Fintype V] [DecidableEq V] [AddCommGroup G] [DecidableEq G] [PartialOrder G] [IsOrderedAddMonoid G] {ω : V → G}
  [GradedRing (Deg ω)] [Height ω] {r : ℕ} {𝔸 : Axes (Deg ω) r} {R : Type} [Ring R] [BigLength R] {a b d : G}
  {V' G' : Type} [Fintype V'] [DecidableEq V'] [AddCommGroup G'] [DecidableEq G'] [PartialOrder G'] [IsOrderedAddMonoid G'] {ω' : V' → G'}
  [GradedRing (Deg ω')] [Height ω'] {𝔸' : Axes (Deg ω') r} [Cells 𝔸] [Cells 𝔸'] {ι κ : Type} [Fintype ι] [Fintype κ] {F F' : RankFn (𝔸.Mod R)}

structure Fits (F : RankFn (𝔸.Mod R)) : Prop where
  low (Y : 𝔸.Mod R) : (∀ b ≥ 0, ∀ j ≥ 0, Y.obj.hl b j = 0) → F.dim Y = 0
  free (a : G) (W : Val R) : a ≤ 0 → ∀ j < (0 : ℤ), F.dim (((O 𝔸 R a).obj W)⟦j⟧) = 0

theorem Fits.isGood (h : Fits F) (l : d + 𝔸.h ≤ 0) : IsGood d F :=
  ⟨fun Y z => h.low Y fun b m => z b (l.trans m), fun a W _ m => h.free a W ((le_add_of_le_of_nonneg m Cells.h_nonneg).trans l)⟩

theorem Fits.congr (h : Fits F) (e : F.dim = F'.dim) : Fits F' := ⟨e ▸ h.1, e ▸ h.2⟩

section

variable {T : GrMod (Deg ω) (ModuleCat.{0} R) ⥤ GrMod (Deg ω') (ModuleCat.{0} R)} {a' b' : G'}
  (J : GrMod.eval _ _ a ⟶ T ⋙ GrMod.eval _ _ a') (K : GrMod.eval _ _ b ⟶ T ⋙ GrMod.eval _ _ b')
  {Φ : 𝔸.Large R ⥤ 𝔸'.Large R} [KeepsFin Φ] (e : 𝔸.of R ⋙ Φ ≅ T ⋙ 𝔸'.of R)

def mate : Fr ω' a' ⟶ Fr ω a ⋙ T where
  app W := lift (M := T.obj _) (gen ω a W ≫ J.app ((Fr ω a).obj W))
  naturality W Y f := by
    rw [map_lift, lift_comp, Category.assoc]
    exact congrArg _ ((Signs.ι_map_assoc ..).symm.trans (_ ≫= J.naturality ((Fr ω a).map f)))

def mateO : O 𝔸' R a' ⟶ O 𝔸 R a ⋙ FinPart.map Φ where
  app W := ObjectProperty.homMk ((𝔸'.of R).map ((mate J).app W.obj) ≫ e.inv.app _)
  naturality _ _ f := ObjectProperty.hom_ext _ ((Functor.whiskerRight (mate J) (𝔸'.of R) ≫ Functor.whiskerLeft (Fr ω a) e.inv).naturality f.hom)

theorem times_mateO {x y} (h : ∀ E, J.app E ≫ (T.obj E).act a' b' y = E.act a b x ≫ K.app E) (W) :
    (timesO 𝔸' R y _ _).app W ≫ (mateO J e).app W = (mateO K e).app W ≫ (FinPart.map Φ).map ((timesO 𝔸 R x _ _).app W) := by
  have : (timesFr ω' y a' b').app W.obj ≫ (mate J).app W.obj = (mate K).app W.obj ≫ T.map ((timesFr ω x a b).app W.obj) := by
    refine (lift_comp ..).trans (.trans (congrArg _ ?_) (lift_comp ..).symm)
    rw [Category.assoc, ((mate J).app W.obj).comm, Category.assoc]
    refine (gen_lift_assoc ..).trans (.trans ?_ (_ ≫= K.naturality ((timesFr ω x a b).app W.obj)))
    refine ((Category.assoc ..).trans (gen ω a W.obj ≫= h ((Fr ω a).obj W.obj))).trans ((Category.assoc ..).symm.trans ?_)
    exact (gen_lift_assoc (M := (Fr ω a).obj W.obj) (gen ω a W.obj ≫ ((Fr ω a).obj W.obj).act a b x) _).symm
  refine ObjectProperty.hom_ext _ (((𝔸'.of R).map_comp_assoc ..).symm.trans ?_)
  rw [this, Functor.map_comp_assoc]
  exact (_ ≫= e.inv.naturality _).trans (Category.assoc ..).symm

end

variable (𝔸 R) in
theorem exists_twist (n) {a' b'} (h : a + n = a') (k : b + n = b') : ∃ (e : O 𝔸 R a ⟶ O 𝔸 R a' ⋙ FinPart.map (𝔸.twist R n))
    (e' : O 𝔸 R b ⟶ O 𝔸 R b' ⋙ FinPart.map (𝔸.twist R n)), (∀ W, IsIso (e.app W)) ∧ (∀ W, IsIso (e'.app W)) ∧
    ∀ x W, (timesO 𝔸 R x _ _).app W ≫ e.app W = e'.app W ≫ (FinPart.map (𝔸.twist R n)).map ((timesO 𝔸 R x _ _).app W) := by
  subst h k
  let J (a) : GrMod.eval (Deg ω) (ModuleCat.{0} R) (a + n) ⟶ GrMod.twistF _ _ n ⋙ GrMod.eval _ _ a := 𝟙 _
  have i (a W) : IsIso ((mateO (J a) (𝔸.twistOf R n)).app W) := by
    have : IsIso ((mate (J a)).app W.obj) := (GrMod.isIso_iff _).2 fun b => by
      have has (d) : (Signs.poly ω (a + n)).Has (b + n) d ↔ (Signs.poly ω a).Has b d := and_congr .rfl (by simp [← add_assoc])
      have e (d) (h : (Signs.poly ω a).Has b d) : Signs.ι _ _ b d ≫ ((mate (J a)).app W.obj).app b = (Signs.poly ω (a + n)).ι W.obj (b + n) d := by
        obtain ⟨m, rfl, -⟩ := Signs.has_poly.1 h
        rw [← gen_act, ← gen_act, Category.assoc, ((mate (J a)).app W.obj).comm]
        exact gen_lift_assoc ..
      refine ⟨Signs.desc _ _ (Signs.ι _ _ b), Signs.hom_ext fun d h => ?_, Signs.hom_ext fun d h => ?_⟩
      · rw [← Category.assoc, e d h]; exact Signs.ι_desc ((has d).2 h) _
      · exact (Signs.ι_desc_assoc h ..).trans (e d ((has d).1 h))
    exact (isIso_iff_of_reflects_iso _ (isFin _).ι).1 (IsIso.comp_isIso' ((𝔸.of R).map_isIso ((mate (J a)).app W.obj)) inferInstance)
  exact ⟨_, _, i a, i b, fun x => times_mateO (J a) (J b) _ fun _ => rfl⟩

theorem Fits.twist (h : Fits F) {n} (p : 0 ≤ n) : Fits (F.comap (FinPart.map (𝔸.twist R n))) := by
  refine ⟨fun Y z => (F.comap_dim ..).trans (h.low _ fun b l j m => (cohomologyLength_twist₂ ..).trans (z _ (add_nonneg l p) j m)), fun a W l j m => ?_⟩
  obtain ⟨e, -, _, -⟩ := exists_twist 𝔸 R n (sub_add_cancel a n) (sub_add_cancel a n)
  rw [F.comap_dim]
  exact (F.dim_iso (((FinPart.map (𝔸.twist R n)).commShiftIso j).app _ ≪≫ (shiftFunctor _ j).mapIso (asIso (e.app W)).symm)).trans
    (h.free _ W (sub_nonpos.2 (l.trans p)) j m)

end FormsAsCovers.Hall.Angles.Free
