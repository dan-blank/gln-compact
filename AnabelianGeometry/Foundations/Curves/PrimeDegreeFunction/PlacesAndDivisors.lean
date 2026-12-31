import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

namespace PadicSections
namespace G

open B

section Val
variable {K : Type} [Field K] (A : ValuationSubring K)

theorem valuation_lt_one_iff_inv_notMem₁₀ {x : K} (hx : x ≠ 0) : A.valuation x < 1 ↔ x⁻¹ ∉ A := by
  rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, not_le]
  have h0 : 0 < A.valuation x := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hx
  rw [one_lt_inv₀ h0]

end Val

section Pl
variable {k E : Type} [Field k] [Field E] [Algebra k E]

theorem exists_valuation_sub_const_lt_one_of_deg_one₂ (W : HPlace k E) (hW : W.deg = 1) {x : E} (hx : x ∈ W.1) :
    ∃ c : k, W.1.valuation (x - algebraMap k E c) < 1 := by
  unfold HPlace.deg at hW
  have h1m : (1 : E) ∈ W.ring := W.1.one_mem
  have hxm : x ∈ W.ring := hx
  have h1 : (⟨1, h1m⟩ : W.ring) ∉ (W.max).comap W.ring.subtype := by
    intro h
    have h' : W.1.valuation 1 < 1 := h
    simp at h'
  have hne : (Submodule.Quotient.mk (⟨1, h1m⟩ : W.ring) :
      W.ring ⧸ (W.max).comap W.ring.subtype) ≠ 0 := by
    rwa [Ne, Submodule.Quotient.mk_eq_zero]
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).1 hW (Submodule.Quotient.mk ⟨x, hxm⟩)
  refine ⟨c, ?_⟩
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at hc
  have h2 : W.1.valuation (c • (1 : E) - x) < 1 := hc
  rw [Algebra.smul_def, mul_one, Valuation.map_sub_swap] at h2
  exact h2

end Pl

end G
end PadicSections
