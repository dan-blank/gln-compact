import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.MaximalQuotient
import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.LocalGlobalData
import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.LiftLength

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Far.Lift.Bridge
open CategoryTheory Limits RamanujanBound RamanujanBound.Slicing RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport GenericFibreTheory.Rational Robustness.Ranks Real ZeroObject
open FormsAsCovers.Shear (tw sec twAdd)
open Language.Thick (coh)
open Transport.Frame (irreg)
open scoped Grand.GradedComplexes

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  [NeZero r] {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {A : Rich 𝔸} {β : Bridge A} {F N Y Z : 𝔸.Mod R} {T : 𝔸.Mod R → ℝ} {w x : ℝ}

variable (β) in
def cross (h : G) (n : ℕ) (Y : 𝔸.Mod R) : (coh 0 Y).obj (n • h) ⟶ (coh 0 Y).obj (n • β.far.h) := (coh 0 Y).act _ _ (β.y ^ n).x

@[reassoc] theorem cross_comm (h n) (f : Y ⟶ Z) : β.cross h n Y ≫ (cohMap f).app _ = (cohMap f).app _ ≫ β.cross h n Z := (cohMap f).comm ..

section
variable (inv : Inv β.charts Y) {D : Support A} (eq : D.h = β.h)
include inv eq

theorem isIso_cross (n) : IsIso (β.cross D.h n Y) := by
  have := inv.isIso (pow_mem β.mem n)
  rw [cross, β.eq, eq, smul_add]; exact isIso_act (y := (β.y ^ n).cen) (g := (β.y ^ n).g) ..

theorem angles (θ) : ((β.far.σ R).below θ Y ↔ (D.σ R).below θ Y) ∧ ((β.far.σ R).above θ Y ↔ (D.σ R).above θ Y) := by
  have := inv.isIso (pow_mem β.mem (numbers r).o)
  have i : (tw 𝔸 R ((numbers r).o • D.h)).obj Y ≅ (tw 𝔸 R ((numbers r).o • β.far.h)).obj Y :=
    Functor.mapIso _ (asIso (sec (β.y ^ (numbers r).o).cen (β.y ^ (numbers r).o).g Y)) ≪≫ twAdd (by simp [β.eq, eq, add_comm]) Y
  have k := ((numbers r).same { A, c := { R } }).2 (h := D.h) β.y.cen (X := (tw 𝔸 R ((numbers r).o • D.h)).obj Y) D.ample (nef_of_mem β.mem) β.y.mem
    (isIso_sec.2 (Same.inverts_tw _ (isIso_sec.1 (inv.isIso β.mem)))) θ
  rw [show D.h + β.y.g = β.far.h by rw [β.eq, eq]] at k
  exact ⟨(below_congr i.symm).trans k.1, (above_congr i.symm).trans k.2⟩

end

variable (β T w) in
abbrev low (Y : 𝔸.Mod R) : ℝ := T Y + -(50 * (numbers r).C * w) * lean β.far.h Y

namespace ApproximatingLocalClass
variable (b : β.ApproximatingLocalClass T w)

abbrev J := β.joint b.D b.eq

def Both : ObjectProperty (𝔸.Mod R) := fun Y => (b.J.cls R).Has Y ∧ β.far.Has Y

variable {b}

namespace Both
variable (y : b.Both Y)
include y

theorem inv : Inv β.charts Y := y.1.2.inv.mono Set.subset_union_right
theorem near : (b.D.cls R).Has Y := ⟨y.1.1, y.1.2.1, y.1.2.inv.mono Set.subset_union_left, y.1.2.3, y.1.2.4⟩
theorem far : (β.far.cls R).Has Y := ⟨⟨(angles y.inv b.eq _).2.2 y.1.1.1, (angles y.inv b.eq _).1.2 y.1.1.2⟩, y.2⟩

theorem sum (z : b.Both Z) : b.Both (Y ⊞ Z) := ⟨y.1.sum z.1, (y.far.sum z.far).2⟩

end Both

variable (b)

instance : HasZeroObject b.Both.FullSubcategory := ⟨⟨0, .zero, (β.far.cls R).zero⟩, .of_full_of_faithful_of_isZero b.Both.ι _ (isZero_zero _)⟩
instance : HasBinaryBiproducts b.Both.FullSubcategory := Class.hasBinary Both.sum

instance : HasFiniteBiproducts b.Both.FullSubcategory :=
  have := hasFiniteProducts_of_has_binary_and_terminal (C := b.Both.FullSubcategory)
  .of_hasFiniteProducts

abbrev rows : b.Both.FullSubcategory ⥤ Rep (Spaces R) (Arrows b.D.charts) where
  obj Y := parallelFamily (b.D.act Y.1)
  map {Y Z} f := Support.rowsMap Y.2.near.2 Z.2.near.2 f.hom
  map_id _ := by ext (_ | _) : 2 <;> exact (At 𝔸 R _).map_id _
  map_comp _ _ := by ext (_ | _) : 2 <;> exact (At 𝔸 R _).map_comp ..

instance : b.rows.Additive := ⟨by intros; ext (_ | _) : 2 <;> exact (At 𝔸 R _).map_add⟩

abbrev toFar : b.Both.FullSubcategory ⥤ (β.far.cls R).prop.FullSubcategory := ObjectProperty.ιOfLE fun _ => Both.far

instance : b.toFar.Additive := ⟨rfl⟩

variable {b}

end ApproximatingLocalClass
end FormsAsCovers.Summit.Far.Lift.Bridge
