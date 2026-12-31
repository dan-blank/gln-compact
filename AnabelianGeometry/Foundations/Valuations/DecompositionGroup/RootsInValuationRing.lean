import Mathlib

namespace PadicSections
namespace G
namespace FamCut

theorem valuationSubring_isUnit_iff_not_zero_or_inv_notMem {L : Type} [Field L] (A : ValuationSubring L) (a : A) :
    IsUnit a ↔ ¬ ((a : L) = 0 ∨ (a : L)⁻¹ ∉ A) := by
  rw [← ValuationSubring.mem_nonunits_iff_or, ValuationSubring.coe_mem_nonunits_iff,
    IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]

end FamCut
end G
end PadicSections
