import Mathlib
import AnabelianGeometry.Foundations.PadicHodgeTheory.Decompletion.TateUnitPowerBound
noncomputable section
open Classical Matrix
namespace PadicSections.G.SectionDatumSenTheory

variable {l : ℕ} [Fact l.Prime] {n : Type} [Fintype n] [DecidableEq n]

theorem T6_A_normNat (a : ℕ) : ‖(a : ℂ_[l])‖ ≤ 1 := by
  have e : (a : ℂ_[l]) = zc (a : ℤ_[l]) := by simp [zc]
  rw [e, tate_norm_zc₃]; exact PadicInt.norm_le_one _

theorem T6_A_normL : ‖(l : ℂ_[l])‖ = (l : ℝ)⁻¹ := by
  have e : (l : ℂ_[l]) = zc (l : ℤ_[l]) := by simp [zc]
  rw [e, tate_norm_zc₃, PadicInt.norm_p]

end PadicSections.G.SectionDatumSenTheory
