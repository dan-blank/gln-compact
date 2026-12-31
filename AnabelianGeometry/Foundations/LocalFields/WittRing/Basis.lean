import Mathlib
import AnabelianGeometry.Foundations.LocalFields.Teichmuller.ResidueField

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

variable {p : ℕ} [Fact p.Prime]

theorem algebraMap_padicInt_padicAlgCl_apply (x : ℤ_[p]) :
    algebraMap ℤ_[p] (PadicAlgCl p) x = ((x : ℚ_[p]) : PadicAlgCl p) := rfl

instance padicAlgClIsTorsionFree : Module.IsTorsionFree ℤ_[p] (PadicAlgCl p) :=
  Module.IsTorsionFree.of_smul_eq_zero fun r m h => by
    rw [Algebra.smul_def, mul_eq_zero] at h
    rcases h with h | h
    · left
      rw [algebraMap_padicInt_padicAlgCl_apply] at h
      have h2 : (r : ℚ_[p]) = 0 := (map_eq_zero_iff _ (algebraMap ℚ_[p] (PadicAlgCl p)).injective).mp h
      exact PadicInt.coe_eq_zero.mp h2
    · exact Or.inr h

end Hzk
end G
end PadicSections
