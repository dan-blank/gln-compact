import ArtinConjecture.AllFields.GammaSpaces.LadderLimits.TateEquivalences
import ArtinConjecture.AllFields.GammaSpaces.LadderLimits.LevelShift
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Lim

attribute [local irreducible] H IsTateEquivalence IsEqv
variable {S : Type} {p : ℕ} [Fact p.Prime] {κ : Type} [Field κ] {n : ℕ} {I J : Type} [SmallCategory I] [SmallCategory J]

lemma H_colim (R : Type) [CommRing R] (i : ℕ) (F : ℕ ⥤ GSp) : (∀ y, ∃ c x, (H R i).map (colimit.ι F c) x = y) ∧
    ∀ c x, (H R i).map (colimit.ι F c) x = 0 → ∃ (c' : ℕ) (h : c ≤ c'), (H R i).map (F.map (homOfLE h)) x = 0 := by
  have t := isColimitOfPreserves (forget _) (isColimitOfPreserves (H R i) (colimit.isColimit F))
  refine ⟨Types.jointly_surjective_of_isColimit t, fun c x h => ?_⟩
  obtain ⟨c', f, e⟩ := (Types.FilteredColimit.isColimit_eq_iff' t (i := c) x (0 : (H R i).obj (F.obj c))).1
    (h.trans (map_zero ((H R i).map (colimit.ι F c)).hom).symm)
  exact ⟨c', f.le, e.trans (map_zero ((H R i).map (F.map f)).hom)⟩

variable (κ I) in
def shuffle : (I × SingleObj κˣ) × ℕ ⥤ (ℕ × I) × SingleObj κˣ where
  obj x := ((x.2, x.1.1), x.1.2)
  map f := ((f.2, f.1.1), f.1.2)
  map_id _ := rfl
  map_comp _ _ := rfl

def tower : KSp κ (ℕ × I) ⥤ I × SingleObj κˣ ⥤ ℕ ⥤ GSp := (Functor.whiskeringLeft _ _ _).obj (shuffle κ I) ⋙ Functor.curry

def sequentialColimit : KSp κ (ℕ × I) ⥤ KSp κ I := tower ⋙ each _ colim

def sequentialColimitRestrict (u : J ⥤ I) (X : KSp κ (ℕ × I)) : sequentialColimit.obj ((scalarDiagramRestriction κ ((𝟭 ℕ).prod u)).obj X) ≅ (scalarDiagramRestriction κ u).obj (sequentialColimit.obj X) :=
  have e {I J : Type} [SmallCategory I] [SmallCategory J] (u : J ⥤ I) (X : I × ℕ ⥤ GSp) :
      Functor.curry.obj (u.prod (𝟭 ℕ) ⋙ X) ≅ u ⋙ Functor.curry.obj X :=
    NatIso.ofComponents (fun j => NatIso.ofComponents (fun a => Iso.refl (X.obj (u.obj j, a))) (by intros; simp)) (by intros; ext1; ext1; simp)
  Functor.isoWhiskerRight (e (u.prod (𝟭 _)) (shuffle κ I ⋙ X)) colim

lemma isMod_sequentialColimit {X : KSp κ (ℕ × I)} (h : IsMod p X) : IsMod p (sequentialColimit.obj X) := by
  refine ⟨fun i n a b c e => ?_, h.bounded.imp fun d hd n hn i => ?_⟩
  · refine (isColimitOfPreserves (H (ZMod p) n) (colimit.isColimit ((tower.obj X).obj (i, .star _)))).hom_ext fun m => ?_
    have w (a) : colimit.ι ((tower.obj X).obj (i, .star _)) m ≫ scal (sequentialColimit.obj X) i a =
      scal X (m, i) a ≫ colimit.ι ((tower.obj X).obj (i, .star _)) m := ι_colimMap _ _
    change (H _ n).map (colimit.ι ((tower.obj X).obj (i, .star _)) m) ≫ _ = (H _ n).map (colimit.ι ((tower.obj X).obj (i, .star _)) m) ≫ _
    rw [Preadditive.comp_add, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, w, w, w,
      Functor.map_comp, Functor.map_comp, Functor.map_comp, ← Preadditive.add_comp]
    exact congrArg (· ≫ _) (h.add (m, i) n a b c e)
  · exact (IsZero.iff_id_eq_zero _).2 <|
      (isColimitOfPreserves (H (ZMod p) n) (colimit.isColimit ((tower.obj X).obj i))).hom_ext fun m => (hd n hn _).eq_of_src _ _

lemma map_colim (X : I × ℕ ⥤ GSp) {i j : I} (f : i ⟶ j) {c c' : ℕ} (h : c ⟶ c') :
    X.map (X := (i, c)) (Y := (j, c')) (f, h) ≫ colimit.ι ((Functor.curry.obj X).obj j) c' =
      colimit.ι ((Functor.curry.obj X).obj i) c ≫ colimMap ((Functor.curry.obj X).map f) := by
  rw [ι_colimMap, ← colimit.w _ h, ← Category.assoc]
  simp

end ArtinAllFields.GammaSpaceModel.Lim
