import Mathlib
import AnabelianGeometry.Foundations.Valuations.GaussValuation.ReductionDefs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B Classical

namespace GrdNineDTri

variable {L : Type} [Field L]

theorem prod_lt {V : ValuationSubring L} (Y : Finset L) (f : L → L)
    (h : ∀ y ∈ Y, V.valuation (f y) ≤ 1) {y₁ : L} (hy₁ : y₁ ∈ Y) (h1 : V.valuation (f y₁) < 1) :
    V.valuation (∏ y ∈ Y, f y) < 1 := by
  rw [map_prod, ← Finset.mul_prod_erase Y _ hy₁]
  have hr : ∏ y ∈ Y.erase y₁, V.valuation (f y) ≤ 1 :=
    Finset.prod_le_one' (fun y hy => h y (Finset.mem_of_mem_erase hy))
  calc V.valuation (f y₁) * ∏ y ∈ Y.erase y₁, V.valuation (f y)
      ≤ V.valuation (f y₁) * 1 := mul_le_mul' le_rfl hr
    _ = V.valuation (f y₁) := mul_one _
    _ < 1 := h1

end GrdNineDTri

end G
end PadicSections
