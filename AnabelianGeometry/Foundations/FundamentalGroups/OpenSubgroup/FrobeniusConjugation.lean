import Mathlib
import AnabelianGeometry.Foundations.Statements.GenericTower.Basic

noncomputable section

namespace PadicSections
namespace G

open B

theorem isGenus_unique₁₁ {K F : Type} [Field K] [Field F] [Algebra K F] {g g' : ℤ}
    (h : IsGenus K F g) (h' : IsGenus K F g') : g = g' := by
  obtain ⟨D, hD⟩ := h.2
  obtain ⟨D', hD'⟩ := h'.2
  have a := (h.1 D').2
  have b := (h'.1 D).2
  omega

end G
end PadicSections

end
