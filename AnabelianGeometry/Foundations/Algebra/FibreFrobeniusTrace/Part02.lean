import Mathlib
import AnabelianGeometry.Foundations.Algebra.FibreFrobeniusTrace.WittResidueMap

noncomputable section

namespace PadicSections
namespace G
namespace FibPtsW3

open Polynomial KummerReductionSourceData WittFunctionFieldModel OmExR WResA FibPtsW FibPtsW2

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]

variable (om : TeichmullerMapData k p) (hadd : IsAdditiveModMaximalIdeal om) (Q F : ℕ) (hQ : Q = p ^ F) (κ : ℕ)

def truncatedWittResidueMap₂ (hκ : 1 ≤ κ) : TruncatedWittModel.PowerQuotientRing (TeichmullerWittSubring k om Q) (p : TeichmullerWittSubring k om Q) κ →+* AlgebraicClosure k :=
  Ideal.Quotient.lift _ (wittResidueMap om hadd Q F hQ) (fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, map_pow, wittResidueMap_prime, zero_pow (by omega), mul_zero])

theorem truncatedWittResidueMap_mk (hκ : 1 ≤ κ) (w : TeichmullerWittSubring k om Q) :
    truncatedWittResidueMap₂ om hadd Q F hQ κ hκ (Ideal.Quotient.mk _ w) = wittResidueMap om hadd Q F hQ w :=
  Ideal.Quotient.lift_mk _ _ _

theorem truncatedWitt_prime_pow_eq_zero : ((p : TruncatedWittModel.PowerQuotientRing (TeichmullerWittSubring k om Q) (p : TeichmullerWittSubring k om Q) κ)) ^ κ = 0 := by
  rw [← map_natCast (Ideal.Quotient.mk _), ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span rfl

theorem truncatedWittResidueMap_eq_zero_iff_mem_span (hF : 1 ≤ F) (hκ : 1 ≤ κ) (r : TruncatedWittModel.PowerQuotientRing (TeichmullerWittSubring k om Q) (p : TeichmullerWittSubring k om Q) κ) :
    truncatedWittResidueMap₂ om hadd Q F hQ κ hκ r = 0 ↔ r ∈ Ideal.span {(p : TruncatedWittModel.PowerQuotientRing (TeichmullerWittSubring k om Q) (p : TeichmullerWittSubring k om Q) κ)} := by
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective r
  rw [truncatedWittResidueMap_mk, wittResidueMap_eq_zero_iff_exists_prime_mul om hadd Q F hQ hF]
  constructor
  · rintro ⟨v, rfl⟩
    rw [map_mul, map_natCast]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  · intro h
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h
    obtain ⟨c', rfl⟩ := Ideal.Quotient.mk_surjective c
    have h2 : Ideal.Quotient.mk (Ideal.span {(p : TeichmullerWittSubring k om Q) ^ κ}) (w - c' * p) = 0 := by
      rw [map_sub, map_mul, map_natCast, hc, sub_self]
    rw [Ideal.Quotient.eq_zero_iff_mem] at h2
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 h2
    refine ⟨c' + d * p ^ (κ - 1), ?_⟩
    have e : (p : TeichmullerWittSubring k om Q) ^ κ = p * p ^ (κ - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [e] at hd
    linear_combination -hd

end FibPtsW3
end G
end PadicSections
