import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.KummerLayer
import AnabelianGeometry.Foundations.Statements.MarkedCurves.AllGenera

noncomputable section

namespace PadicSections
namespace G
namespace FixedCuspReduction

open B

theorem mem_of_root {F : Type} [Field F] (V : ValuationSubring F) (x : F) (m : ℕ) (hm : 2 ≤ m)
    (hx : x ^ m = x) : x ∈ V := by
  by_cases h0 : x = 0
  · rw [h0]; exact V.zero_mem
  have hA : x ^ (m - 1) = 1 :=
    mul_right_cancel₀ h0 (by rw [← pow_succ, show m - 1 + 1 = m by omega, hx, one_mul])
  have h3 : x ^ (m - 2) = x⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← pow_succ, show m - 2 + 1 = m - 1 by omega, hA])
  rcases V.mem_or_inv_mem x with h | h
  · exact h
  · have : x = x⁻¹ ^ (m - 2) := by rw [inv_pow, h3, inv_inv]
    rw [this]; exact pow_mem h _


variable {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] {l : ℕ}

def conjTowerAut {S : Set (HPlace k L)} (σL : L ≃+* L) (gq : twT k L A l S ≃+* twT k L A l S)
    (hgq : ∀ y : L, gq (algebraMap L _ y) = algebraMap L _ (σL y)) (σ : towerGaloisGroup₂ k L A l S) :
    towerGaloisGroup₂ k L A l S :=
  AlgEquiv.ofRingEquiv (f := (gq.symm.trans σ.toRingEquiv).trans gq) (fun y => by
    have hs : gq.symm (algebraMap L _ y) = algebraMap L _ (σL.symm y) := by
      apply gq.injective
      rw [RingEquiv.apply_symm_apply, hgq, RingEquiv.apply_symm_apply]
    rw [RingEquiv.trans_apply, RingEquiv.trans_apply, hs]
    change gq (σ (algebraMap L _ (σL.symm y))) = _
    rw [AlgEquiv.commutes, hgq, RingEquiv.apply_symm_apply])

theorem conjTowerAut_apply {S : Set (HPlace k L)} (σL : L ≃+* L) (gq : twT k L A l S ≃+* twT k L A l S)
    (hgq : ∀ y : L, gq (algebraMap L _ y) = algebraMap L _ (σL y)) (σ : towerGaloisGroup₂ k L A l S) (x) :
    conjTowerAut σL gq hgq σ x = gq (σ (gq.symm x)) := rfl

end FixedCuspReduction
end G
end PadicSections
