import Mathlib
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.RankOneStatements

noncomputable section

namespace PadicSections
namespace Z

open B V

section Gen

variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem isGenus_unique₁₆ {g g' : ℤ} (h : IsGenus K L g) (h' : IsGenus K L g') : g = g' := by
  obtain ⟨D, hD⟩ := h.2
  obtain ⟨D', hD'⟩ := h'.2
  have a := (h'.1 D).2
  have b := (h.1 D').2
  omega

end Gen

end Z
end PadicSections
