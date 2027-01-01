import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.LocalGlobalComparison
import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.ApproximateIsomorphismPullbackLeak
import Mathlib.CategoryTheory.Linear.FunctorCategory

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Far.Lift.Bridge
open CategoryTheory Limits RamanujanBound RamanujanBound.Slicing RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport GenericFibreTheory.Rational Robustness.Ranks
open Language.Thick (coh)
open Transport.Frame (irreg)
open scoped Grand.GradedComplexes ModuleCat.Algebra

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  [NeZero r] {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {A : Rich 𝔸} {β : Bridge A} {F Y : 𝔸.Mod R} {T : 𝔸.Mod R → ℝ} {w e γ : ℝ}
  {V V' : Big.{1}} {Θ : (β.far.cls R).prop.FullSubcategory ⥤ V.V} {X X' : Ops (Sym A) (Spaces R)}

variable (r) in
def graphActionConstant : ℝ := (10 ^ 9 * (numbers r).C) ^ 2

theorem le_rule_const_mul (D : Support A) (pos : 0 ≤ e) : e ≤ (D.rule R).K * e ∧ (D.rule R).K * e ≤ graphActionConstant r * e ∧ (D.rule R).K ^ 2 * e = graphActionConstant r * e :=
  have one : 1 ≤ 10 ^ 9 * (numbers r).C := by linarith [(numbers r).big.1]
  ⟨le_mul_of_one_le_left pos one, mul_le_mul_of_nonneg_right (le_self_pow₀ one two_ne_zero) pos, rfl⟩

variable (T w Θ) in
structure IsHeart : Prop where
  test : (β.far.cls R).IsTest (β.low T w)
  pos : 0 ≤ w
  additive : Θ.Additive
  coker {Y Z : (β.far.cls R).prop.FullSubcategory} (f : Y ⟶ Z) : len (cokernel (Θ.map f)) = (β.far.cls R).corank (β.low T w) f.hom

namespace IsHeart
variable (h : IsHeart T w Θ)
include h

theorem map (J : LenFunctor ℚ V.V V'.V 1) : IsHeart T w (Θ ⋙ J.toFunctor) :=
  have := h.3
  ⟨h.1, h.2, inferInstance, fun f => by simp [← h.coker, len_cokernel, len_obj J.toFunctor, rank_map J.toFunctor]⟩

end IsHeart

namespace ApproximatingLocalClass
variable (b : β.ApproximatingLocalClass T w)

variable (Θ) in
structure Over where
  H : Rep (Spaces R) (Arrows b.D.charts) ⥤ V.V
  lifts : Lifts H ((b.D.rule R).size b.t)
  τ (F : b.Both.FullSubcategory) : H.obj (b.rows.obj F) ⟶ Θ.obj (b.toFar.obj F)
  natural {O F : b.Both.FullSubcategory} (p : O ⟶ F) : τ O ≫ Θ.map (b.toFar.map p) = H.map (b.rows.map p) ≫ τ F
  epi (F : b.Both.FullSubcategory) : (b.D.cls R).Spans (b.D.rule R).A (Y := F.1) (𝟙 _) → Epi (τ F)

variable (X e) in
structure End where
  F : b.Both.FullSubcategory
  near : b.J.Near X.e F.1 e
  narrow : (b.D.σ R).Between (-(1 / 5)) (1 / 5) F.1
  close : (b.D.cls R).ν b.t F.1 - (β.far.cls R).ν (β.low T w) F.1 ≤ graphActionConstant r * e

variable {b}

def Over.map (o : b.Over Θ) (J : LenFunctor ℚ V.V V'.V 1) : b.Over (Θ ⋙ J.toFunctor) :=
  ⟨_, o.lifts.map J, fun F => J.map (o.τ F), fun p => (J.map_comp ..).symm.trans ((J.congr_map (o.natural p)).trans (J.map_comp ..)),
    fun F k => have := o.epi F k; J.toFunctor.map_epi (o.τ F)⟩

namespace End
variable (E : b.End e X)

abbrev fst := E.near.fst ≫ β.cross b.D.h (r + 1) E.F.1
variable (h : IsHeart T w Θ)
include h

end End
end ApproximatingLocalClass
end FormsAsCovers.Summit.Far.Lift.Bridge
