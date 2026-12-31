import Mathlib
import AnabelianGeometry.Foundations.Algebra.FibreFrobeniusTrace.CardinalityPower
import AnabelianGeometry.Foundations.Algebra.WittLift.TeichmuellerUnit
import AnabelianGeometry.Foundations.Algebra.TruncatedWittLifts.ReductionCompatibility

noncomputable section

namespace PadicSections
namespace G
namespace FibPtsChi

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel GeoOfTrD GeoOfTrT FibPtsW FibPtsW2 FibPtsW3 FibPtsFib
  TeichmuellerIterate AlgebraMapIterate Classical

section Base
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Finite k] [CharP k p]
  (om : TeichmullerMapData k p) (hadd : IsAdditiveModMaximalIdeal om) (q : ℕ) (hq : q = Nat.card k)

include hq in
theorem pow_q_pow_eq_self (j : ℕ) (a : k) : a ^ (q ^ j) = a := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, pow_mul, ih, hq, TeichmullerLiftPowers.pow_natCard_eq_self]

include hq in
theorem algebraMap_pow_card_pow_eq_self (j : ℕ) (a : k) :
    (algebraMap k (AlgebraicClosure k) a) ^ (q ^ j) = algebraMap k (AlgebraicClosure k) a := by
  rw [← map_pow, pow_q_pow_eq_self q hq]

theorem tQ_eq_of_mem_WF (Q : ℕ) (x : AlgebraicClosure k) (h : om.om x ∈ TeichmullerWittSubring k om Q) :
    tQ om Q x = ⟨om.om x, h⟩ := by
  unfold tQ
  rw [dif_pos h]

variable (j F2 : ℕ) (hQ2 : q ^ j = p ^ F2) (κ : ℕ) (hκ : 1 ≤ κ)

include hq in
theorem incl_teichmullerLift (a : k) (hm : om.om (algebraMap k (AlgebraicClosure k) a) ∈ TeichmullerWittSubring k om (q ^ j)) :
    incl om q j (tk om q a) = ⟨om.om (algebraMap k (AlgebraicClosure k) a), hm⟩ := by
  apply Subtype.ext
  unfold incl
  rw [Subring.coe_inclusion, TeichmullerLiftPowers.coe_teichmullerLift om q hq]

include hq in
theorem res_inclusion_teichmullerLift (a : k) :
    truncatedWittResidueMap₂ om hadd (q ^ j) F2 hQ2 κ hκ (iR om q j κ (Ideal.Quotient.mk _ (tk om q a))) =
      algebraMap k _ a := by
  have hm : om.om (algebraMap k (AlgebraicClosure k) a) ∈ TeichmullerWittSubring k om (q ^ j) :=
    teichmuller_mem_of_pow_eq_self om (q ^ j) F2 hQ2 _ (algebraMap_pow_card_pow_eq_self q hq j a)
  have e1 : iR om q j κ (Ideal.Quotient.mk _ (tk om q a)) =
      Ideal.Quotient.mk _ (incl om q j (tk om q a)) := Ideal.quotientMap_mk
  rw [e1, truncatedWittResidueMap_mk, incl_teichmullerLift om q hq j a hm, wittResidueMap_teichmuller]

end Base

section Eta
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Finite k] [CharP k p]
  (om : TeichmullerMapData k p) (hadd : IsAdditiveModMaximalIdeal om) (q : ℕ) (hq : q = Nat.card k) (κ : ℕ) (hκ : 1 ≤ κ)
  (j F2 : ℕ) (hQ2 : q ^ j = p ^ F2) (Fs : Finset k) (Fb : Polynomial (Polynomial k))
  (ev : A0k om (q ^ j) κ Fs →+* WittLevelRing om (q ^ j) κ) (z : WittLevelRing om (q ^ j) κ)
  (hz1 : ev (yA _ _) = z) (hz2 : ∀ r, ev (algebraMap _ (A0k om (q ^ j) κ Fs) (C r)) = r)

include hz2 in
theorem eta_C (r : WittLevelRing om q κ) :
    (ev.comp (i0 om q j κ Fs)) (algebraMap _ (A0k om q κ Fs) (C r)) = iR om q j κ r := by
  rw [RingHom.comp_apply, i0_alg, Polynomial.map_C, hz2]

include hq hz1 hz2 in
theorem pair_std (x : AdjoinRoot ((LevelPolynomialLift om q κ Fs Fb).map (ev.comp (i0 om q j κ Fs))) →ₐ[WittLevelRing om (q ^ j) κ]
      WittLevelRing om (q ^ j) κ) (a : k) :
    truncatedWittResidueMap₂ om hadd (q ^ j) F2 hQ2 κ hκ (x (fibreSpecialization (ev.comp (i0 om q j κ Fs)) (LevelPolynomialLift om q κ Fs Fb)
      (algebraMap (WittLevelRing om q κ) _ (Ideal.Quotient.mk _ (tk om q a))))) = algebraMap k _ a := by
  rw [alg_eq, fibreSpecialization_of, eta_C om q κ j Fs ev hz2, AlgHom.commutes, Algebra.algebraMap_self,
    RingHom.id_apply, res_inclusion_teichmullerLift om hadd q hq j F2 hQ2 κ hκ]

end Eta

end FibPtsChi
end G
end PadicSections
