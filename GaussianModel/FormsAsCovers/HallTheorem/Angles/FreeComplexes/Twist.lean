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

end FormsAsCovers.Hall.Angles.Free
