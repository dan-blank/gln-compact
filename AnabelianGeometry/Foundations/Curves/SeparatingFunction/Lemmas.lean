import Mathlib
import AnabelianGeometry.Foundations.Valuations.GaussValuation.ReductionDefs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B Classical

namespace GrdNineDGlue

variable {L : Type} [Field L]

theorem val_one {V : ValuationSubring L} {x : L} (hx : x ∈ V) (hx' : x⁻¹ ∈ V) (h0 : x ≠ 0) :
    V.valuation x = 1 := by
  have h1 := (V.valuation_le_one_iff x).2 hx
  have h2 := (V.valuation_le_one_iff _).2 hx'
  have h3 : V.valuation x * V.valuation x⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ h0, map_one]
  refine le_antisymm h1 ?_
  calc (1 : V.ValueGroup) = V.valuation x * V.valuation x⁻¹ := h3.symm
    _ ≤ V.valuation x * 1 := mul_le_mul' le_rfl h2
    _ = V.valuation x := mul_one _

theorem lt_of_inv_not_mem {V : ValuationSubring L} {x : L} (h : x⁻¹ ∉ V) :
    V.valuation x < 1 := by
  have hx : x ∈ V := (V.mem_or_inv_mem x).resolve_right h
  have h0 : x ≠ 0 := by rintro rfl; exact h (by simp)
  rcases lt_or_eq_of_le ((V.valuation_le_one_iff x).2 hx) with h1 | h1
  · exact h1
  · exfalso; apply h
    rw [← V.valuation_le_one_iff, map_inv₀, h1, inv_one]

variable {k₁ : Type} [Field k₁] [Algebra k₁ L]

end GrdNineDGlue

end G
end PadicSections
