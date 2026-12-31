import Mathlib
import AnabelianGeometry.Foundations.GaloisRepresentations.OrdinaryPlaces.Statements

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem norm_prime_Om_eq_inv (l : ℕ) [Fact l.Prime] : ‖(l : EllAdicAlgClosure l)‖ = (l : ℝ)⁻¹ := by
  have h := PadicAlgCl.norm_extends l (l : ℚ_[l])
  rw [Padic.norm_p] at h
  rw [← h]
  simp

theorem norm_prime_Om_lt_one (l : ℕ) [Fact l.Prime] : ‖(l : EllAdicAlgClosure l)‖ < 1 := by
  rw [norm_prime_Om_eq_inv]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : l.Prime).one_lt)

theorem norm_prime_Om_pos (l : ℕ) [Fact l.Prime] : 0 < ‖(l : EllAdicAlgClosure l)‖ := by
  rw [norm_prime_Om_eq_inv]
  have : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  positivity

end FunctionFieldLFunctionRoots
end G
end PadicSections
