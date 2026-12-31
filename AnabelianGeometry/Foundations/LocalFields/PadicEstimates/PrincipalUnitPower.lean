import Mathlib
import AnabelianGeometry.Foundations.LocalFields.PadicComplex.CyclotomicAction

noncomputable section
open Classical
namespace PadicSections.G.SectionDatumSenTheory
variable {l : ℕ} [Fact l.Prime]

theorem padicComplex_norm_prime₁₁ : ‖(l : ℂ_[l])‖ = (l : ℝ)⁻¹ := by
  have : (l : ℂ_[l]) = zc (l : ℤ_[l]) := by rw [map_natCast]
  rw [this, norm_padicInt_coe_padicComplex, PadicInt.norm_p]

end PadicSections.G.SectionDatumSenTheory
