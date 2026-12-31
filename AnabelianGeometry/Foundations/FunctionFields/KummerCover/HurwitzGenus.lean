import Mathlib
import AnabelianGeometry.Foundations.FunctionFields.KummerCover.UnramifiedStatement
import AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.ClassicalTheorems
import AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.BasicProperties

namespace PadicSections
namespace H

open PadicSections.B

theorem isGenus_unique₁₂ {K F : Type} [Field K] [Field F] [Algebra K F] {g g' : ℤ}
    (h : IsGenus K F g) (h' : IsGenus K F g') : g = g' := by
  obtain ⟨D, hD⟩ := h.2
  obtain ⟨D', hD'⟩ := h'.2
  have h1 := (h.1 D').2
  have h2 := (h'.1 D).2
  omega

end H
end PadicSections
