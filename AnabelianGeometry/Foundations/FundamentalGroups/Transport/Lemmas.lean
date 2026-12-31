import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.Transport.Towers

noncomputable section

namespace PadicSections
namespace G
namespace StabilizerTransport

open B CompatibleAutomorphismTransport ValuationSubringImage₂ TowerTransport₂

variable {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A']
  {thK : k ≃+* k'} {thL : L ≃+* L'} {th : A ≃+* A'}

def tT (hk : Compat thK thL) (hL : Compat thL th) (l : ℕ) {S : Set (HPlace k L)}
    {S' : Set (HPlace k' L')} (hS : PlaceSetsCorrespond thL S S') : twT k L A l S ≃+* twT k' L' A' l S' :=
  (ifPreE thL.symm th.symm (compat_symm hL) (twT k L A l S)).symm.trans
    (IntermediateField.equivOfEq (unramifiedTower_transport_eq hk hL l hS)).toRingEquiv

theorem compat_tT (hk : Compat thK thL) (hL : Compat thL th) (l : ℕ) {S : Set (HPlace k L)}
    {S' : Set (HPlace k' L')} (hS : PlaceSetsCorrespond thL S S') : Compat thL (tT hk hL l hS) :=
  fun x => Subtype.ext (hL x)

section
variable {l : ℕ} {S : Set (HPlace k L)} {S' : Set (HPlace k' L')}
  (tE : twT k L A l S ≃+* twT k' L' A' l S') (hc : Compat thL tE)

def PlR (W : towerPlace k L A l S) (W' : towerPlace k' L' A' l S') : Prop := ∀ x, x ∈ W.1 ↔ tE x ∈ W'.1

include hc in
theorem exists_related_towerPlace_right (hk : Compat thK thL) (W : towerPlace k L A l S) : ∃ W', PlR tE W W' := by
  refine ⟨⟨valuationSubringMap tE W.1, fun h => W.2.1 ((valuationSubring_eq_top_iff_of_mem_iff tE (valuationSubringMap_spec tE W.1)).2 h), fun c' => ?_⟩,
    valuationSubringMap_spec tE W.1⟩
  have h1 := (valuationSubringMap_spec tE W.1 _).1 (W.2.2 (thK.symm c'))
  rwa [hc, hk, RingEquiv.apply_symm_apply] at h1

theorem stab_map {W : towerPlace k L A l S} {W' : towerPlace k' L' A' l S'} (hR : PlR tE W W') :
    (twStab W).map (conjAutMulEquiv thL tE hc).toMonoidHom = twStab W' := by
  ext σ'
  constructor
  · rintro ⟨σ, hσ, rfl⟩ a'
    change tE (σ (tE.symm a')) ∈ W'.1 ↔ a' ∈ W'.1
    rw [← hR, hσ, hR, RingEquiv.apply_symm_apply]
  · intro hσ'
    refine ⟨(conjAutMulEquiv thL tE hc).symm σ', fun a => ?_, by simp⟩
    rw [conjAutMulEquiv_symm_apply, hR, RingEquiv.apply_symm_apply, hσ', ← hR]

include hc in
theorem comap_iff {W : towerPlace k L A l S} {W' : towerPlace k' L' A' l S'} (hR : PlR tE W W')
    {V : HPlace k L} {V' : HPlace k' L'} (hV : PlacesCorrespond thL V V') :
    W.1.comap (algebraMap L _) = V.1 ↔ W'.1.comap (algebraMap L' _) = V'.1 := by
  have key : ∀ x, x ∈ W.1.comap (algebraMap L _) ↔ thL x ∈ W'.1.comap (algebraMap L' _) := by
    intro x
    rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, hR, hc]
  constructor
  · intro h
    ext y
    have h1 := key (thL.symm y)
    rw [RingEquiv.apply_symm_apply] at h1
    rw [← h1, h, hV, RingEquiv.apply_symm_apply]
  · intro h
    ext x
    rw [key, h, ← hV]

end

end StabilizerTransport
end G
end PadicSections
