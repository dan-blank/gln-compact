import GaussianModel.FormsAsCovers.ShearedStability.RankBounds.SlopeConstants
import GaussianModel.FormsAsCovers.ShearedStability.RankBounds.RankUpperBound
import GaussianModel.Ramanujan.Stability.Sums

noncomputable section
namespace FormsAsCovers.Shear
open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing RamanujanBound.Descent ZeroObject

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D]
  {D' : Type*} [Category D'] [Preadditive D'] [HasZeroObject D'] [HasShift D' ℤ] [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D']
  {σ : Stability D} {δ : D → ℝ} {A B E F Q T X : D} {θ c c' β C κ κ' : ℝ}

structure IsSection (up : D ⥤ D) (z : ∀ E, E ⟶ up.obj E) : Prop where
  comm {A B : D} (f : A ⟶ B) : f ≫ z B = z A ≫ up.map f
  fibre (E : D) : Nonempty (cone (z (up.obj E)) ≅ cone (z E))

variable (D) in
structure Curve where
  up : D ⥤ D
  [commShift : up.CommShift ℤ]
  [triangulated : up.IsTriangulated]
  [equivalence : up.IsEquivalence]
  (x y : ∀ E, E ⟶ up.obj E)
  section_x : IsSection up x
  section_y : IsSection up y
  koszul (E : D) : IsExt E (up.obj E ⊞ up.obj E) (up.obj (up.obj E))

attribute [instance] Curve.commShift Curve.triangulated Curve.equivalence

inductive Steps (σ : Stability D) (β : ℝ) (Q : D) : D → D → Prop
  | nil {F : D} : IsZero F → Steps σ β Q F Q
  | cons {F T G U N T' F' : D} : Steps σ β Q F T → IsExt G T U → IsExt N U T' → σ.Between (-(π / 2) - β) (-(π / 2)) N → (F' ≅ F ⊞ G) →
    Steps σ β Q F' T'

theorem Steps.map (h : Steps σ β Q F T) {σ' : Stability D'} (Φ : D ⥤ D') [Φ.CommShift ℤ] [Φ.IsTriangulated] (t : σ.Turns σ'.toSlicing Φ.obj 0) :
    Steps σ' β (Φ.obj Q) (Φ.obj F) (Φ.obj T) := by
  have := preservesBinaryBiproducts_of_preservesBiproducts Φ
  induction h with
  | nil z => exact .nil (Φ.map_isZero z)
  | cons _ u v b e k => exact k.cons (u.map Φ) (v.map Φ) (t.between b).mono (Φ.mapIso e ≪≫ Φ.mapBiprod ..)

theorem isTri_biprod_map {A' B' X' : D} {f : A ⟶ B} {g : B ⟶ X} {f' : A' ⟶ B'} {g' : B' ⟶ X'} (t : IsTri f g) (t' : IsTri f' g') :
    IsTri (biprod.map f f') (biprod.map g g') := by
  let e (A : Bool → D) : ∐ A ≅ A true ⊞ A false :=
    ⟨Sigma.desc (Bool.rec biprod.inr biprod.inl), biprod.desc (Sigma.ι A true) (Sigma.ι A false), by ext ⟨⟩ <;> simp, by ext <;> simp⟩
  have n {A B : Bool → D} (f : ∀ i, A i ⟶ B i) : Limits.Sigma.map f ≫ (e B).hom = (e A).hom ≫ biprod.map (f true) (f false) :=
    Sigma.hom_ext _ _ fun i => by cases i <;> simp [e]
  exact (IsTri.sigma (A := Bool.rec A' A) (B := Bool.rec B' B) (C := Bool.rec X' X) (f := Bool.rec f' f) (g := Bool.rec g' g)
    (Bool.rec t' t)).of_iso (e _) (e _) (e _) (n _) (n _)

def IsSection.biprodIso {up : D ⥤ D} [up.Additive] {z : ∀ E, E ⟶ up.obj E} (h : IsSection up z) (A B : D) :
    (cone (z (A ⊞ B)))⟦(-1 : ℤ)⟧ ≅ (cone (z A))⟦(-1 : ℤ)⟧ ⊞ (cone (z B))⟦(-1 : ℤ)⟧ :=
  have := preservesBinaryBiproducts_of_preservesBiproducts up
  have := preservesBinaryBiproducts_of_preservesBiproducts (shiftFunctor D (-1 : ℤ))
  (shiftFunctor D (-1 : ℤ)).mapIso (coneCongr (.refl _) (up.mapBiprod A B).symm (f := biprod.map (z A) (z B))
    (by
      rw [Iso.symm_hom, Functor.mapBiprod_inv, Iso.refl_hom, Category.id_comp]
      apply biprod.hom_ext'
      · rw [biprod.inl_map_assoc, biprod.inl_desc, h.comm]
      · rw [biprod.inr_map_assoc, biprod.inr_desc, h.comm]) ≪≫
    (isTri_biprod_map (tri_cone (z A)) (tri_cone (z B))).coneIso) ≪≫ Functor.mapBiprod ..

variable [IsTriangulated D]

namespace Curve
variable (L : Curve D)

def stage (σ : Stability D) (Q : D) : ℕ → D
  | 0 => Q
  | l + 1 => σ.hi (-(π / 2)) (L.up.obj (stage σ Q l))

def next (σ : Stability D) (Q : D) (l : ℕ) : L.up.obj (L.stage σ Q l) ⟶ L.stage σ Q (l + 1) := σ.hiπ ..

def toStage (σ : Stability D) (Q : D) : ∀ l, Q ⟶ L.stage σ Q l
  | 0 => 𝟙 Q
  | l + 1 => toStage σ Q l ≫ L.y _ ≫ L.next σ Q l

def total (σ : Stability D) (Q : D) : ℕ → D
  | 0 => 0
  | l + 1 => total σ Q l ⊞ L.stage σ Q l

variable {L} {z : ∀ E, E ⟶ L.up.obj E}

variable (t : σ.Turns σ.toSlicing L.up.obj β)
include t

omit [IsTriangulated D] in
theorem exists_koszul (x : σ.below θ X) : ∃ Y, IsExt Y (X ⊞ X) (L.up.obj X) ∧ σ.below (θ + β) Y :=
  have e := L.up.asEquivalence.counitIso.app X
  ⟨_, (L.koszul _).of_iso (.refl _) (biprod.mapIso e e) (L.up.mapIso e), (Turns.inverse (e := L.up.asEquivalence) t).below x⟩

omit [IsTriangulated D] in
theorem below_up (l : β ≤ 1) (x : σ.below θ X) : σ.below θ (L.up.obj X) :=
  have ⟨_, u, y⟩ := exists_koszul t x; u.below₃ y (x.biprod x) (by linarith [two_le_pi])

theorem ceil_up (h : IsSlope σ δ β C) (x : σ.below (π / 2) X) (k : Ceil σ δ c X) : Ceil σ δ (2 * c) (L.up.obj X) :=
  have ⟨_, u, y⟩ := exists_koszul t x
  ((k.ext h.additive (.biprod ..) k).ext h.additive u.rot (h.steep.ceil h.additive h.pos.le (y.shift 1))).mono

omit [IsTriangulated D] in
theorem heart_stage (o : β ≤ 1) (q : InHeart σ Q) : ∀ l, InHeart σ (L.stage σ Q l)
  | 0 => q
  | l + 1 => (below_up t o (heart_stage o q l).2).between_hi _

omit [IsTriangulated D] in
theorem steps (o : β ≤ 1) (q : InHeart σ Q) (s : IsSection L.up z) : ∀ l, Steps σ β Q ((cone (z (L.total σ Q l)))⟦(-1 : ℤ)⟧) (L.stage σ Q l)
  | 0 => .nil <| Functor.map_isZero _ <| (ext_cone (z 0)).rot.isZero (L.up.map_isZero (isZero_zero _)) (Functor.map_isZero _ (isZero_zero _))
  | l + 1 => (steps o q s l).cons (ext_cone (z _)).inv (σ.isExt (-(π / 2)) _) ((t.above (heart_stage t o q l).1).between_lo _) (s.biprodIso ..)

variable (h : IsSlope σ δ β C) {i : X ⟶ E} {p : E ⟶ Q} (u : IsTri i p) (x : σ.below (π / 2) X) (k : Ceil σ δ c X) (hy : σ.mass (cone (L.y E)) ≤ κ)
include h u x k hy

theorem exists_stage (l : ℕ) : ∃ (X' E' : D) (f : E ⟶ E') (j : X' ⟶ E') (g : E' ⟶ L.stage σ Q l), IsTri j g ∧ f ≫ g = p ≫ L.toStage σ Q l ∧
    σ.below (π / 2) X' ∧ Ceil σ δ (2 ^ l * c) X' ∧ σ.mass (cone f) ≤ l * κ ∧ ∀ z, IsSection L.up z → σ.mass (cone (z E')) = σ.mass (cone (z E)) := by
  induction l with
  | zero =>
    exact ⟨X, E, 𝟙 _, i, p, u, (Category.id_comp p).trans (Category.comp_id p).symm, x, k.mono,
      by simp [σ.mass_zero ((tri_cone (𝟙 E)).isIso_left.1 inferInstance)], fun _ _ => rfl⟩
  | succ l ih =>
    obtain ⟨X', E', f, j, g, u, e, x, k, m, same⟩ := ih
    obtain ⟨Y, j', u'⟩ := IsTri.cocone (L.up.map g ≫ L.next σ Q l)
    obtain ⟨_, _, o, -⟩ := (u.map L.up).octahedral_cocone (σ.isTri (-(π / 2)) _) u'
    refine ⟨Y, _, f ≫ L.y E', j', _, u', ?_, o.isExt.below₂ (below_up t h.le_one x) (σ.below_lo ..).mono,
      ((ceil_up t h x k).ext h.additive o.isExt (.of_below h.additive (σ.below_lo ..))).mono (le_of_eq (by ring)), ?_,
      fun z s => (σ.mass_iso (s.fibre E').some).trans (same z s)⟩
    · rw [Category.assoc, ← reassoc_of% L.section_y.comm g, reassoc_of% e, toStage]
    · push_cast; linarith [σ.isNorm.le_add (ext_comp (f := f) (g := L.y E') rfl), same _ L.section_y]

end Curve
end FormsAsCovers.Shear
