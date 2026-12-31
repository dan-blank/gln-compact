import AnabelianGeometry.Foundations.Statements.UnitRootCharacters.ValuationReduction
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesDegreeOne

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

section
variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem place_valuation_const_eq_one₉ (y : B.HPlace k L) (c : k) (hc : c ≠ 0) :
    y.1.valuation (algebraMap k L c) = 1 := by
  have h1 : y.1.valuation (algebraMap k L c) ≤ 1 := (y.1.valuation_le_one_iff _).2 (y.2.1 c)
  have h2 : y.1.valuation (algebraMap k L c⁻¹) ≤ 1 := (y.1.valuation_le_one_iff _).2 (y.2.1 _)
  rw [map_inv₀, map_inv₀] at h2
  have hne : y.1.valuation (algebraMap k L c) ≠ 0 := by
    rw [Ne, Valuation.zero_iff]; exact (map_ne_zero _).2 hc
  exact le_antisymm h1 (by simpa using (inv_le_one₀ (zero_lt_iff.2 hne)).1 h2)

end

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
