import Mathlib
import AnabelianGeometry.Foundations.Curves.FieldMap.Statement
import AnabelianGeometry.Foundations.Curves.FieldMap.ValuesAtPlaces

namespace PadicSections
namespace G

open PadicSections.B

theorem OOpMvB_lt_aux {L : Type} [Field L] (B : ValuationSubring L) (y : L) :
    B.valuation y < 1 ↔ (y = 0 ∨ y⁻¹ ∉ B) := by
  by_cases hy : y = 0
  · subst hy; simp
  · simp only [hy, false_or]
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, not_le]
    have h0 : 0 < B.valuation y := by
      rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hy
    rw [one_lt_inv₀ h0]

theorem OOpMvB_comap_lt {L M : Type} [Field L] [Field M] (A : ValuationSubring M) (f : L →+* M)
    (x : L) : (A.comap f).valuation x < 1 ↔ A.valuation (f x) < 1 := by
  rw [OOpMvB_lt_aux, OOpMvB_lt_aux, ValuationSubring.mem_comap, map_inv₀,
    map_eq_zero_iff f f.injective]

variable {k F K₁ : Type} [Field k] [Field F] [Algebra k F] [Field K₁] [Algebra k K₁]

theorem OOpMvB_fin_unit [IsAlgClosed k] (hK : IsFunField k K₁) {x : K₁} (hx : x ≠ 0) :
    {P : HPlace k K₁ | ¬ (x ∈ P.1 ∧ ¬ P.1.valuation x < 1)}.Finite := by
  obtain ⟨D, hD⟩ := fontaineMazurCompatibleSystem₂_div hK hx
  refine D.support.finite_toSet.subset fun P hP => ?_
  simp only [Set.mem_setOf_eq] at hP
  simp only [Finset.mem_coe, Finsupp.mem_support_iff]
  intro h0
  apply hP
  rw [fontaineMazurCompatibleSystem₂_mem_iff hK hD, fontaineMazurCompatibleSystem₂_lt_iff hK hD, h0]
  omega

theorem OOpMvB_fin_zero [IsAlgClosed k] (hK : IsFunField k K₁) {x : K₁} (hx : x ≠ 0) :
    {P : HPlace k K₁ | P.1.valuation x < 1}.Finite :=
  (OOpMvB_fin_unit hK hx).subset fun P hP h => h.2 hP

end G
end PadicSections
