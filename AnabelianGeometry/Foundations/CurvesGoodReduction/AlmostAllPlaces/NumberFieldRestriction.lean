import Mathlib
import AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.AlmostAllPlacesStatement
import AnabelianGeometry.Foundations.CurvesGoodReduction.AlmostAllPlaces.ValuationRestriction

noncomputable section

universe u

namespace PadicSections
namespace V

open Polynomial

def ValuationComapInclusion {K : Type*} {K' : Type*} [Field K] [Field K'] [Algebra K K']
    (O : ValuationSubring K') : O.comap (algebraMap K K') →+* O :=
  (algebraMap K K').restrict (O.comap (algebraMap K K')) O fun _ hx =>
    ValuationSubring.mem_comap.1 hx

instance isLocalHom_valuationComapInclusion {K : Type*} {K' : Type*} [Field K] [Field K'] [Algebra K K']
    (O : ValuationSubring K') : IsLocalHom (ValuationComapInclusion (K := K) O) := by
  refine ⟨fun x hx => ?_⟩
  obtain ⟨w, hw⟩ := hx
  have h1 : ((w : O) : K') * ((w⁻¹ : Oˣ) : O) = 1 := by
    rw [← Subring.coe_mul, Units.mul_inv]
    rfl
  have hw' : ((w : O) : K') = algebraMap K K' (x : K) := by rw [hw]; rfl
  have h0 : (x : K) ≠ 0 := fun h => by
    rw [hw', h, map_zero, zero_mul] at h1
    exact zero_ne_one h1
  have hi : (x : K)⁻¹ ∈ O.comap (algebraMap K K') := by
    rw [ValuationSubring.mem_comap, map_inv₀, ← hw', inv_eq_of_mul_eq_one_right h1]
    exact (w⁻¹ : Oˣ).1.2
  exact ⟨⟨x, ⟨_, hi⟩, Subtype.ext (mul_inv_cancel₀ h0), Subtype.ext (inv_mul_cancel₀ h0)⟩, rfl⟩

end V
end PadicSections
