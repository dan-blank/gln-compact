import Mathlib
import AnabelianGeometry.Foundations.FormalGeometry.WittLiftTrace.FibreStatements
import AnabelianGeometry.Foundations.Algebra.FibreFrobeniusTrace.Part02

noncomputable section

namespace PadicSections
namespace G
namespace TeichmuellerIterate

open Polynomial

variable {A : Type} [CommRing A]

def sIter (si : A →+* A) : ℕ → (A →+* A)
  | 0 => RingHom.id A
  | n + 1 => si.comp (sIter si n)

section W
open FibPtsW FibPtsW2 FibPtsW3 KummerReductionSourceData WittFunctionFieldModel
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]
  (om : TeichmullerMapData k p) (hadd : IsAdditiveModMaximalIdeal om) (Q F : ℕ) (hQ : Q = p ^ F) (κ : ℕ)

theorem truncatedWittResidueMap_pow_eq_self (hκ : 1 ≤ κ) (a : TruncatedWittModel.PowerQuotientRing (TeichmullerWittSubring k om Q) (p : TeichmullerWittSubring k om Q) κ) :
    truncatedWittResidueMap₂ om hadd Q F hQ κ hκ a ^ Q = truncatedWittResidueMap₂ om hadd Q F hQ κ hκ a := by
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [truncatedWittResidueMap_mk]
  exact wittResidueMap_pow_eq_self om hadd Q F hQ w

def teich (hκ : 1 ≤ κ) (a : TruncatedWittModel.PowerQuotientRing (TeichmullerWittSubring k om Q) (p : TeichmullerWittSubring k om Q) κ) :
    TruncatedWittModel.PowerQuotientRing (TeichmullerWittSubring k om Q) (p : TeichmullerWittSubring k om Q) κ :=
  Ideal.Quotient.mk _ ⟨om.om (truncatedWittResidueMap₂ om hadd Q F hQ κ hκ a),
    teichmuller_mem_of_pow_eq_self om Q F hQ _ (truncatedWittResidueMap_pow_eq_self om hadd Q F hQ κ hκ a)⟩

theorem teich_pow (hF : 1 ≤ F) (hκ : 1 ≤ κ) (a : TruncatedWittModel.PowerQuotientRing (TeichmullerWittSubring k om Q) (p : TeichmullerWittSubring k om Q) κ)
    (F0 : ℕ) (hF0 : 1 ≤ F0) :
    a ^ ((p ^ F0) ^ (κ - 1)) = teich om hadd Q F hQ κ hκ a ^ ((p ^ F0) ^ (κ - 1)) := by
  have hres : truncatedWittResidueMap₂ om hadd Q F hQ κ hκ (a - teich om hadd Q F hQ κ hκ a) = 0 := by
    rw [map_sub, teich, truncatedWittResidueMap_mk, wittResidueMap_teichmuller, sub_self]
  rw [truncatedWittResidueMap_eq_zero_iff_mem_span om hadd Q F hQ κ hF hκ, Ideal.mem_span_singleton] at hres
  have h1 := dvd_sub_pow_of_dvd_sub hres (κ - 1)
  rw [show κ - 1 + 1 = κ by omega, truncatedWitt_prime_pow_eq_zero, zero_dvd_iff, sub_eq_zero] at h1
  have e : (p ^ F0) ^ (κ - 1) = p ^ (κ - 1) * p ^ ((F0 - 1) * (κ - 1)) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    have : F0 = (F0 - 1) + 1 := by omega
    conv_lhs => rw [this]
    ring
  rw [e, pow_mul, h1, ← pow_mul]

end W

section I0
open KummerReductionSourceData WittFunctionFieldModel GeoOfTrD
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] (om : TeichmullerMapData k p) (q j κ : ℕ) (Fs : Finset k)

theorem i0_alg (P : (WittLevelRing om q κ)[X]) :
    i0 om q j κ Fs (algebraMap _ (A0k om q κ Fs) P) =
      algebraMap _ (A0k om (q ^ j) κ Fs) (P.map (iR om q j κ)) :=
  IsLocalization.lift_eq _ _

end I0

end TeichmuellerIterate
end G
end PadicSections
