import AnabelianGeometry.Foundations.Statements.UnitRootCharacters.GeometricCurve
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

theorem uniformizer_ne_zero₅ {k L : Type} [Field k] [Field L] [Algebra k L] (V : B.HPlace k L) (s : L)
    (hs : B.IsUnif V s) : s ≠ 0 := by
  rintro rfl
  apply V.2.2
  rw [eq_top_iff]
  intro b _
  by_contra hb
  have hb0 : b ≠ 0 := fun h => hb (h ▸ V.1.zero_mem)
  have h1 : 1 < V.1.valuation b := by
    rw [← not_le, ValuationSubring.valuation_le_one_iff]; exact hb
  have h2 : V.1.valuation b⁻¹ < 1 := by
    rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h1
  have h3 := hs.2 b⁻¹ h2
  rw [map_zero, le_zero_iff, map_eq_zero, inv_eq_zero] at h3
  exact hb0 h3

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
