import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.LimitSections.UnramifiedLimit

open Polynomial

namespace PadicSections
namespace B
namespace PFrob

variable {p : ℕ} [hp : Fact p.Prime]

instance torsionFree : Module.IsTorsionFree ℤ_[p] (PadicAlgCl p) := by
  rw [Module.isTorsionFree_iff_smul_eq_zero]
  intro r m h
  rw [Algebra.smul_def, mul_eq_zero] at h
  refine h.imp_left fun h => ?_
  rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (PadicAlgCl p)] at h
  exact IsFractionRing.injective ℤ_[p] ℚ_[p]
    ((algebraMap ℚ_[p] (PadicAlgCl p)).injective (h.trans (map_zero _).symm))

end PFrob

end B
end PadicSections
