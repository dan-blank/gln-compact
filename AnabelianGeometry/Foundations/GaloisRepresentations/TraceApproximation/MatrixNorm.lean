import Mathlib
import AnabelianGeometry.Foundations.GaloisRepresentations.OrdinaryPlaces.Statements

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {l : ℕ} [Fact l.Prime]

theorem ellAdicAlgClosure_norm_ell_eq_inv : ‖(l : EllAdicAlgClosure l)‖ = (l : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[l] (EllAdicAlgClosure l)), norm_algebraMap', Padic.norm_p]

theorem ellAdicAlgClosure_norm_ell_pos : 0 < ‖(l : EllAdicAlgClosure l)‖ := by
  rw [ellAdicAlgClosure_norm_ell_eq_inv]; exact inv_pos.2 (Nat.cast_pos.2 (Fact.out : l.Prime).pos)

theorem ellAdicAlgClosure_norm_ell_lt_one : ‖(l : EllAdicAlgClosure l)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[l] (EllAdicAlgClosure l)), norm_algebraMap']; exact Padic.norm_p_lt_one

end FunctionFieldLFunctionRoots
end G
end PadicSections
