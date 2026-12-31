import Mathlib

namespace PadicSections
namespace G

open scoped Nat

theorem PadicExpConvergenceBall.norm_natCast (l : ℕ) [Fact l.Prime] (n : ℕ) : ‖(n : ℂ_[l])‖ = ‖(n : ℚ_[l])‖ := by
  have h := PadicComplex.norm_extends' l (n : ℚ_[l])
  rw [← h]
  congr 1
  simp

theorem PadicExpConvergenceBall.norm_l (l : ℕ) [Fact l.Prime] : ‖(l : ℂ_[l])‖ = (l : ℝ)⁻¹ := by
  rw [PadicExpConvergenceBall.norm_natCast]; exact Padic.norm_p

end G
end PadicSections
