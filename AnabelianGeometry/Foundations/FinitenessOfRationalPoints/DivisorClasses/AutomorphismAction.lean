import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.ArithmeticStage.CoverAndWildPlace

namespace PadicSections
namespace B
namespace ConstantAutPlaceAction

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem pow_apply (σ : F ≃+* F) (n : ℕ) (f : F) : (σ ^ (n + 1)) f = (σ ^ n) (σ f) := by
  rw [pow_succ]; rfl

theorem pow_fix (σ : F ≃+* F) (h : ∀ z : K, σ (algebraMap K F z) = algebraMap K F z) (n : ℕ)
    (z : K) : (σ ^ n) (algebraMap K F z) = algebraMap K F z := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_apply, h, ih]

end ConstantAutPlaceAction
end B
end PadicSections
