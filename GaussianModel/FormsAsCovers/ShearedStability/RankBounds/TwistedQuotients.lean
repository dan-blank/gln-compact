import GaussianModel.FormsAsCovers.ShearedStability.RankBounds.SlopeConstants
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

variable [IsTriangulated D]

end FormsAsCovers.Shear
