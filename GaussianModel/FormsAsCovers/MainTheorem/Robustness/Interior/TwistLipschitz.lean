import GaussianModel.FormsAsCovers.MainTheorem.Robustness.Interior.NestedRows
import GaussianModel.FormsAsCovers.SheafTests.Complexes.ConesCommute

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Inner
open CategoryTheory RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Transport Filter Topology QuaternionForms Hodge Set
open Grand.Limit (Divisors IsConvex)
open Language.Thick (coh)
open scoped ENNReal

open Limits GenericFibreTheory.Rational
open Grand.GradedComplexes hiding mulFormComplexMap
open FormsAsCovers.Shear (tw twAdd twZero)
open FormsAsCovers.Tests.Mods hiding tw twAdd twZero

theorem kills_res {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
    {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {y : Form 𝒜} {E : 𝔸.Large R} (k : Kills y (𝟙 E)) (z : Form 𝒜) : Kills y (𝟙 (Descent.cone (E.times z.cen z.g))) := by
  have strict {E : 𝔸.Large R} {K} (i : E ≅ (𝔸.Q R).obj K) : Kills y (𝟙 E) ↔ (𝔸.Q R).map (mulFormComplexMap₂ y K) = 0 :=
    kills_id.trans ((Preadditive.IsIso.comp_right_eq_zero ..).symm.trans ((Eq.congr_left (Strict.toTwist (x := y.cen) (a := y.g) i)).trans (Preadditive.IsIso.comp_left_eq_zero ..)))
  rw [strict E.complexIso] at k
  rw [strict (timesCone z E.complexIso)]
  generalize E.cx = K at k
  let T := Operation.cone 𝔸 (toTwistF 𝒜 (ModuleCat.{0} R) z.cen z.g)
  have n {K L} (f : K ⟶ L) := NatIso.naturality_1 (Localization.fac (W := weak 𝔸 R) (T.F ⋙ 𝔸.Q R) (fun _ _ f h => T.weak f h) (𝔸.Q R)) f
  have zero : (𝔸.Q R).map (T.F.map (mulFormComplexMap₂ y K)) = 0 := by
    rw [← Functor.comp_map, ← n, Functor.comp_map, k, ← (𝔸.Q R).map_zero, ← Functor.comp_map, n, Functor.map_zero]
  have e := cone_natural (mulFormComplexMap₂ z K) (mulFormComplexMap₂ y) (fun _ _ _ _ u => ((toTwistF 𝒜 _ y.cen y.g).naturality u).symm) (mulFormComplexMap₂_comm y _)
  have m := CochainComplex.mappingCone.map_comp _ _ _ _ _ (mulFormComplexMap₂_comm z (mulFormComplexMap₂ y K)).symm (𝟙 _) _ ((times_twistComm z y.g K).1.trans (Category.id_comp _).symm)
  simp only [Category.comp_id, (times_twistComm y z.g K).2] at m
  rw [(Iso.eq_comp_inv _).2 (e.trans m), Functor.map_comp, Functor.map_comp]
  exact ((zero =≫ _) =≫ _).trans (by simp only [zero_comp])

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {𝒰 : Ultrafilter ι} {C : ι → Cover X} {Z : ∀ i, Set (Form ((C i).Y.all.deg (C i).H))}

section
variable {C : Cover X} {E F G : C.Cx} {h h' : Deg C.H}

def Stout (h : Deg C.H) (E : C.Cx) : Prop := Tendsto (thinOf h · E) (𝓝[>] 0) (𝓝 0)

theorem stout_iff : Stout h E ↔ HasDeepSizeBound (Y := fun _ => C.Y) (pure () : Ultrafilter Unit).1 (fun _ => h) fun _ => E := by
  refine ⟨fun k ε p => (k.add ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const (size h E))).eventually_le_const (by simpa), fun k => tendsto_order.2 ⟨?_, ?_⟩⟩
  exacts [fun _ l => .of_forall fun _ => l.trans_le (thin_nonneg ..), fun _ p => (k.thin (half_pos p)).mono fun _ l => lt_of_le_of_lt l (half_lt_self p)]

namespace Stout
variable (s : Stout h E)
include s

theorem change (am : IsAmple C.A h) (n : h' ∈ C.A.nef) : Stout h' E :=
  let ⟨_, p, e⟩ := ((eventually_gt_atTop 0).and (eventually_dominates am n)).exists
  stout_iff.2 ((stout_iff.1 s).change p (.of_forall fun _ => ⟨am.nef, e⟩))

end Stout
end

section
variable {i : ι} {E F : (C i).Cx} {h : Deg (C i).H} {t : (C i).Cx → ℝ}

theorem has_iff (am : IsAmple (C i).A h) : (kind (Z i)).Has h E ↔ Stout (C i).p E ∧ ∀ y ∈ Z i, Kills y (𝟙 E.obj) :=
  ⟨fun k => ⟨Stout.change k.1 am (C i).ample.nef, fun y m => kills_id.2 (congrArg (·.hom) (k.2 y m))⟩,
    fun k => ⟨k.1.change (C i).ample am.nef, fun y m => ObjectProperty.hom_ext _ (kills_id.1 (k.2 y m)), nofun⟩⟩

namespace Member
variable (m : Member C Z i E)
include m

theorem of (a : Stout (C i).p E → Stout (C i).p F) (b : ∀ y, Kills y (𝟙 E.obj) → Kills y (𝟙 F.obj)) : Member C Z i F :=
  (has_iff (C i).ample).2 (((has_iff (C i).ample).1 m).imp a fun k y m => b y (k y m))

end Member
end

variable {h α : ∀ i, Deg (C i).H} {t : ∀ i, (C i).Cx → ℝ} {Q : ∀ i, (C i).Cx} {k m ξ : ℝ}

end FormsAsCovers.Summit.Robustness.Inner
