import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.NumberFieldInstance
import AnabelianGeometry.Foundations.FundamentalGroups.Sections.ConjugateStabilisers
import AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.GaloisOverBase
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroMaximalIdeal.PlacesOverPoints
import AnabelianGeometry.Foundations.Curves.ProjectiveLinePlaces.FinitePlaceOverPoint
import AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.Transitivity

noncomputable section

namespace PadicSections
namespace G
namespace CuspGroupConjugate

open B HR GenusZeroSpecialisation

variable {K : Type} [Field K] {l n : ℕ} {a : Fin n → Option (HE.Cl K)}

theorem X_sub_algebraMap_closure_ne_zero (c : HE.Cl K) : (RatFunc.X - algebraMap (HE.Cl K) (RatFunc (HE.Cl K)) c) ≠ 0 := by
  rw [PlaceOverPointUniqueness.sub_C_eq]
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ (RatFunc (HE.Cl K)))).2 (Polynomial.X_sub_C_ne_zero c)

def pl (e : TowerAutPairGroup l a)
    (W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a)) :
    towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a) :=
  ⟨W.1.comap (e.1.2.symm : MarkedLineTower l a ≃+* MarkedLineTower l a).toRingHom, fun h => W.2.1 (by
      ext x
      refine ⟨fun _ => trivial, fun _ => ?_⟩
      have hx : e.1.2 x ∈ W.1.comap (e.1.2.symm : MarkedLineTower l a ≃+* MarkedLineTower l a).toRingHom := by rw [h]; trivial
      rw [ValuationSubring.mem_comap] at hx
      simpa using hx),
    fun c => by
      rw [ValuationSubring.mem_comap]
      have h1 : (e.1.2 : MarkedLineTower l a ≃+* MarkedLineTower l a) (cM l a (e.1.1.symm c)) = cM l a c := by
        rw [e.2.2, AlgEquiv.apply_symm_apply]
      have h2 : (e.1.2.symm : MarkedLineTower l a ≃+* MarkedLineTower l a) (cM l a c) = cM l a (e.1.1.symm c) := by
        rw [RingEquiv.symm_apply_eq, h1]
      show (e.1.2.symm : MarkedLineTower l a ≃+* MarkedLineTower l a) (cM l a c) ∈ W.1
      rw [h2]; exact W.2.2 _⟩

theorem mem_pl_iff_symm_mem (e : TowerAutPairGroup l a)
    (W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a)) (z : MarkedLineTower l a) :
    z ∈ (pl e W).1 ↔ (e.1.2.symm : MarkedLineTower l a ≃+* MarkedLineTower l a) z ∈ W.1 := Iff.rfl

theorem symm_t (e : TowerAutPairGroup l a) : (e.1.2.symm : MarkedLineTower l a ≃+* MarkedLineTower l a) (tM l a) = tM l a := by
  rw [RingEquiv.symm_apply_eq]; exact e.2.1.symm

theorem symm_c (e : TowerAutPairGroup l a) (c : HE.Cl K) :
    (e.1.2.symm : MarkedLineTower l a ≃+* MarkedLineTower l a) (cM l a c) = cM l a (e.1.1.symm c) := by
  rw [RingEquiv.symm_apply_eq, e.2.2, AlgEquiv.apply_symm_apply]

theorem iff_fix (e : TowerAutPairGroup l a)
    (W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a))
    (f : RatFunc (HE.Cl K))
    (hf : (e.1.2.symm : MarkedLineTower l a ≃+* MarkedLineTower l a) (algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) f) =
      algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) f) :
    f ∈ (pl e W).1.comap (algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a)) ↔
      f ∈ W.1.comap (algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a)) := by
  rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, mem_pl_iff_symm_mem]
  show (e.1.2.symm : MarkedLineTower l a ≃+* MarkedLineTower l a) (algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) f) ∈ W.1 ↔ _
  rw [hf]

theorem lt_fix (e : TowerAutPairGroup l a)
    (W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a))
    (f : RatFunc (HE.Cl K))
    (hf : (e.1.2.symm : MarkedLineTower l a ≃+* MarkedLineTower l a) (algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) f) =
      algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) f) :
    ((pl e W).1.comap (algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a))).valuation f < 1 ↔
      (W.1.comap (algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a))).valuation f < 1 := by
  have hfi : (e.1.2.symm : MarkedLineTower l a ≃+* MarkedLineTower l a) (algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) f⁻¹) =
      algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) f⁻¹ := by
    rw [map_inv₀, map_inv₀, hf]
  rw [RatFuncPlaceTransport.val_lt_iff, RatFuncPlaceTransport.val_lt_iff, iff_fix e W _ hfi]

theorem gt_fix (e : TowerAutPairGroup l a)
    (W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a))
    (f : RatFunc (HE.Cl K))
    (hf : (e.1.2.symm : MarkedLineTower l a ≃+* MarkedLineTower l a) (algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) f) =
      algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) f) :
    1 < ((pl e W).1.comap (algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a))).valuation f ↔
      1 < (W.1.comap (algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a))).valuation f := by
  rw [← not_le, ← not_le, ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff,
    iff_fix e W f hf]

theorem below_eq (e : TowerAutPairGroup l a) (hfx : Fixed a) (i : Fin n)
    (W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a))
    (V0 : HPlace (HE.Cl K) (RatFunc (HE.Cl K))) (hV0 : OverPt (a i) V0)
    (hW : W.1.comap (algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a)) = V0.1) :
    (pl e W).1.comap (algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a)) = V0.1 := by
  set A := (pl e W).1.comap (algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a)) with hAdef
  have key : (∀ c, a i = some c → A.valuation (RatFunc.X - algebraMap (HE.Cl K) (RatFunc (HE.Cl K)) c) < 1) ∧
      (a i = none → 1 < A.valuation RatFunc.X) := by
    constructor
    · intro c hc
      have hg : e.1.1.symm c = c := by
        have h1 := hfx e.1.1 i
        rw [hc] at h1
        have h2 : e.1.1 c = c := by simpa using h1
        rw [AlgEquiv.symm_apply_eq, h2]
      have hfix : (e.1.2.symm : MarkedLineTower l a ≃+* MarkedLineTower l a) (algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a)
          (RatFunc.X - algebraMap (HE.Cl K) (RatFunc (HE.Cl K)) c)) =
          algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) (RatFunc.X - algebraMap (HE.Cl K) (RatFunc (HE.Cl K)) c) := by
        rw [map_sub, map_sub]
        show (e.1.2.symm : MarkedLineTower l a ≃+* MarkedLineTower l a) (tM l a) - (e.1.2.symm : MarkedLineTower l a ≃+* MarkedLineTower l a) (cM l a c) = tM l a - cM l a c
        rw [symm_t, symm_c, hg]
      rw [hAdef, lt_fix e W _ hfix, hW]
      have := hV0; rw [hc] at this; exact this
    · intro hc
      have hfix : (e.1.2.symm : MarkedLineTower l a ≃+* MarkedLineTower l a) (algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) RatFunc.X) =
          algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) RatFunc.X := symm_t e
      rw [hAdef, gt_fix e W _ hfix, hW]
      have := hV0; rw [hc] at this; exact this
  have hne : A ≠ ⊤ := by
    intro hA
    cases h : a i with
    | none =>
      have h1 := key.2 h
      have h2 : A.valuation RatFunc.X ≤ 1 := (ValuationSubring.valuation_le_one_iff _ _).2 (by rw [hA]; trivial)
      exact absurd h1 (not_lt.2 h2)
    | some c =>
      have h1 := key.1 c h
      rw [RatFuncPlaceTransport.val_lt_iff] at h1
      rcases h1 with h1 | h1
      · exact X_sub_algebraMap_closure_ne_zero c h1
      · exact h1 (by rw [hA]; trivial)
  let V1 : HPlace (HE.Cl K) (RatFunc (HE.Cl K)) := ⟨A, fun c => (pl e W).2.2 c, hne⟩
  have hV1 : OverPt (a i) V1 := by
    cases h : a i with
    | none => exact key.2 h
    | some c => exact key.1 c h
  exact congrArg Subtype.val (GenusZeroPlaceUniqueness.uniq_pt (a i) V1 V0 hV1 hV0)

theorem trans (W W' : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a))
    (hWW : W.1.comap (algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a)) = W'.1.comap (algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a))) :
    ∃ g : MarkedLineGaloisGroup l a, ∀ z, z ∈ W'.1 ↔ g.symm z ∈ W.1 := by
  have hG : IsGalois (RatFunc (HE.Cl K)) (MarkedLineTower l a) := tower_isGalois _ _ _ l _
  obtain ⟨σ, hσ⟩ := PadicSections.K.S3ValT.main (RatFunc (HE.Cl K)) (MarkedLineTower l a) hG W.1 W'.1 (fun x => by
    have h1 : algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) x ∈ W.1 ↔
      x ∈ W.1.comap (algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a)) := Iff.rfl
    have h2 : algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) x ∈ W'.1 ↔
      x ∈ W'.1.comap (algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a)) := Iff.rfl
    rw [h1, h2, hWW])
  refine ⟨σ, fun z => ?_⟩
  rw [← hσ (σ.symm z), AlgEquiv.apply_symm_apply]

def cj (e : TowerAutPairGroup l a) (x : (towerPairProj l a).ker) : (towerPairProj l a).ker :=
  ⟨e * (x : TowerAutPairGroup l a) * e⁻¹, (towerPairProj l a).normal_ker.conj_mem _ x.2 e⟩

end CuspGroupConjugate

end G
end PadicSections
