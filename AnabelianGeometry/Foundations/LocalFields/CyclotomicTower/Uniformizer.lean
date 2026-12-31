import Mathlib
import AnabelianGeometry.Foundations.Statements.SenTheory.SenOperatorFamily
import AnabelianGeometry.Foundations.LocalFields.PadicEstimates.RelativeError
namespace PadicSections.G.CyclotomicUniformizerNorm
open PadicSections.G.SectionDatumSenTheory

theorem norm_l (l : ℕ) [Fact l.Prime] : ‖(l : ℂ_[l])‖ = (l : ℝ)⁻¹ := by
  have h0 := PadicComplex.norm_extends' (p := l) (l : ℚ_[l])
  have e : ((l : ℚ_[l]) : ℂ_[l]) = (l : ℂ_[l]) := by
    first | rfl | simp
  rw [e, Padic.norm_p] at h0
  exact h0

end PadicSections.G.CyclotomicUniformizerNorm
