import Mathlib
import AnabelianGeometry.Foundations.Algebra.WittLift.Statements

noncomputable section

namespace PadicSections
namespace G
namespace TeichmullerLiftPowers

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel TeichmullerLiftProperties

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]

theorem teichmullerMap_one₃ (om : TeichmullerMapData k p) : om.om 1 = 1 := by
  obtain ⟨n, hn, h⟩ := om.root 1 one_ne_zero
  have h0 : om.om 1 ≠ 0 := by
    intro h0
    rw [h0, zero_pow] at h
    · exact zero_ne_one h
    · have : 2 ≤ p ^ n := le_trans (Fact.out : p.Prime).two_le
        (Nat.le_self_pow (by omega) p)
      omega
  have h2 := om.mul 1 1
  rw [mul_one] at h2
  have : om.om 1 * (om.om 1 - 1) = 0 := by rw [mul_sub, ← h2]; ring
  rcases mul_eq_zero.mp this with h3 | h3
  · exact absurd h3 h0
  · exact sub_eq_zero.mp h3

theorem pow_natCard_eq_self [Finite k] (a : k) : a ^ Nat.card k = a := by
  have := Fintype.ofFinite k
  rw [Nat.card_eq_fintype_card, FiniteField.pow_card]

theorem coe_teichmullerLift [Finite k] (om : TeichmullerMapData k p) (q : ℕ) (hq : q = Nat.card k) (a : k) :
    ((tk om q a : TeichmullerWittSubring k om q) : PadicAlgCl p) = om.om (algebraMap k (AlgebraicClosure k) a) := by
  have hmem : om.om (algebraMap k (AlgebraicClosure k) a) ∈ TeichmullerWittSubring k om q := by
    apply Subring.subset_closure
    right
    refine ⟨algebraMap k (AlgebraicClosure k) a, ?_, rfl⟩
    show (algebraMap k (AlgebraicClosure k) a) ^ q = _
    rw [← map_pow, hq, pow_natCard_eq_self]
  unfold tk
  rw [dif_pos hmem]

end TeichmullerLiftPowers
end G
end PadicSections
