import Mathlib
import AnabelianGeometry.Foundations.Curves.MovingPoints.Valuations

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.O

variable {k F K₁ : Type} [Field k] [Field F] [Algebra k F] [Field K₁] [Algebra k K₁]

theorem finite_places_valuation_lt_one₅ [IsAlgClosed k] (hK : IsFunField k K₁) {y : K₁} (hy : y ≠ 0) :
    {P : HPlace k K₁ | P.1.valuation y < 1}.Finite := by
  obtain ⟨D, hD⟩ := fontaineMazurCompatibleSystem₂_div hK hy
  refine D.support.finite_toSet.subset fun P hP => ?_
  have h := (fontaineMazurCompatibleSystem₂_lt_iff hK hD P).1 hP
  rw [Finset.mem_coe, Finsupp.mem_support_iff]
  omega

end G
end PadicSections
end
