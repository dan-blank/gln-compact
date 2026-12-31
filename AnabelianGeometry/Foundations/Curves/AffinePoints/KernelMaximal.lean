import Mathlib
import AnabelianGeometry.Foundations.Assembly.KummerReduction.Reduction

noncomputable section

namespace PadicSections
namespace G
namespace AffinePointKernelMaximal

open KummerReductionSourceData

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem val_one (v : ValuationSubring K) (z : K) (hz : z ∈ v) (hzi : z⁻¹ ∈ v) (h0 : z ≠ 0) :
    v.valuation z = 1 := by
  have hu : IsUnit (⟨z, hz⟩ : v) :=
    IsUnit.of_mul_eq_one (⟨z⁻¹, hzi⟩ : v) (Subtype.ext (mul_inv_cancel₀ h0))
  exact (v.valuation_eq_one_iff _).mp hu

theorem y_ne (y : K) (hT : Transcendental k y) : y ≠ 0 := fun h => hT (h ▸ isAlgebraic_zero)

theorem y_mem (y th : K) (Fs : Finset k) : y ∈ Algebra.adjoin k ({y, (LinearFactorProduct₃ y Fs)⁻¹, th} : Set K) :=
  Algebra.subset_adjoin (by simp)

end AffinePointKernelMaximal
end G
end PadicSections
