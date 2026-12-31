import AnabelianGeometry.Foundations.GaloisCohomology.KummerTheory.PicardTorsionComparison

noncomputable section

namespace PadicSections
namespace G
namespace KummerConstantField

open HE LFunctionModPrime KummerReductionSourceData
open Classical

variable {K : Type} [Field K] {l p : ℕ} [NeZero l]

section PhS
variable {kk : Type} [Field kk] [Fact p.Prime] [CharP (Cl K) p]

theorem comap_ne_top (s : GK K) {w : ValuationSubring (Cl K)} (hw : w ≠ ⊤) :
    w.comap (s : Cl K →+* Cl K) ≠ ⊤ := by
  intro h
  apply hw
  rw [eq_top_iff]
  intro a _
  have h1 : s⁻¹ a ∈ w.comap (s : Cl K →+* Cl K) := by rw [h]; exact ValuationSubring.mem_top _
  have h2 : s (s⁻¹ a) ∈ w := h1
  rwa [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] at h2

end PhS

end KummerConstantField
end G
end PadicSections
