import AnabelianGeometry.Foundations.LocalFields.LAdicLogarithm.UltrametricEstimates

noncomputable section

namespace PadicSections
namespace G
namespace PadicLogLimitConvergence

open Filter Topology

variable (l : ℕ) [Fact l.Prime]

theorem padicAlgCl_norm_prime₃ : ‖(l : PadicAlgCl l)‖ = (l : ℝ)⁻¹ := by
  have h := PadicAlgCl.norm_extends (p := l) (l : ℚ_[l])
  rw [map_natCast, Padic.norm_p] at h
  exact h

theorem padicAlgCl_norm_prime_lt_one₅ : ‖(l : PadicAlgCl l)‖ < 1 := by
  rw [padicAlgCl_norm_prime₃]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : l.Prime).one_lt)

end PadicLogLimitConvergence
end G
end PadicSections
