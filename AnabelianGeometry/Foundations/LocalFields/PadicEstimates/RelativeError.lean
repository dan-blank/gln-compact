import Mathlib
import AnabelianGeometry.Foundations.Statements.SenTheory.SenOperatorFamily
namespace PadicSections.G.RelativeError

variable {F : Type} [NormedField F] [IsUltrametricDist F]

theorem rel_refl (x : F) {ε : ℝ} (hε : 0 ≤ ε) : ‖x - x‖ ≤ ε * ‖x‖ := by
  simp only [sub_self, norm_zero]; positivity

end PadicSections.G.RelativeError
