import Mathlib
import AnabelianGeometry.Foundations.FieldTheory.FrobeniusLimit.FinitelyManyZeros

noncomputable section

namespace PadicSections
namespace G
namespace ValuationRingIntegrality

open B

variable {F : Type} [Field F]

theorem mem_of_pow (u : ValuationSubring F) (x : F) (n : ℕ) (hn : 2 ≤ n) (h : x ^ n = x) : x ∈ u := by
  by_contra hW
  have h1 : 1 < u.valuation x := by
    rw [← not_le, u.valuation_le_one_iff]; exact hW
  have h3 := pow_lt_pow_right₀ h1 (show 1 < n by omega)
  rw [pow_one, ← map_pow, h] at h3
  exact lt_irrefl _ h3

variable {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]

theorem algebraMap_finiteField_mem_valuationSubring₄ (v : ValuationSubring K) (c : ka) : algebraMap ka K c ∈ v := by
  haveI := Fintype.ofFinite ka
  refine mem_of_pow v _ (Fintype.card ka) (Fintype.one_lt_card) ?_
  rw [← map_pow, FiniteField.pow_card]

theorem notMem_fin (hK : B.IsFunField ka K) (c : K) : {v : ValuationSubring K | c ∉ v}.Finite := by
  refine ((ClosureZerosFinite.pole_fin hK c).image (fun V : B.HPlace ka K => V.1)).subset ?_
  intro v hv
  have hne : v ≠ ⊤ := by rintro rfl; exact hv trivial
  exact ⟨⟨v, fun a => algebraMap_finiteField_mem_valuationSubring₄ v a, hne⟩, hv, rfl⟩

end ValuationRingIntegrality
end G
end PadicSections

end
