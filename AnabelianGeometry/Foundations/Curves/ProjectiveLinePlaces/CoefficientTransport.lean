import Mathlib
import AnabelianGeometry.Foundations.Curves.ProjectiveLinePlaces.PlacesOverPoints

noncomputable section

namespace PadicSections
namespace G
namespace HR
namespace RatFuncPlaceTransport

open B Polynomial

variable {k : Type} [Field k]

def tT (θ : k ≃+* k) : RatFunc k ≃+* RatFunc k :=
  IsFractionRing.ringEquivOfRingEquiv (Polynomial.mapEquiv θ)

theorem tT_C (θ : k ≃+* k) (c : k) : tT θ (algebraMap k (RatFunc k) c) = algebraMap k (RatFunc k) (θ c) := by
  rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, ← RatFunc.algebraMap_C]
  unfold tT
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  simp

theorem tT_X (θ : k ≃+* k) : tT θ RatFunc.X = RatFunc.X := by
  rw [← RatFunc.algebraMap_X]
  unfold tT
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  simp

theorem val_lt_iff {L : Type} [Field L] (A : ValuationSubring L) (x : L) :
    A.valuation x < 1 ↔ x = 0 ∨ x⁻¹ ∉ A := by
  by_cases h0 : x = 0
  · simp [h0]
  · simp only [h0, false_or]
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀]
    have hv : A.valuation x ≠ 0 := by simpa using h0
    rw [not_le, one_lt_inv₀ (zero_lt_iff.2 hv)]

end RatFuncPlaceTransport
end HR
end G
end PadicSections
