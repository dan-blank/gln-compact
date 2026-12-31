import Mathlib
import AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZero

noncomputable section

namespace PadicSections
namespace G
namespace CrossRatioConstants

open B

variable {k' : Type} [Field k'] {l n : ℕ} {a : Fin n → Option k'}

theorem cM_inj : Function.Injective (HR.cM l a : k' → HR.MarkedLineTower l a) := by
  intro x y h
  exact (algebraMap k' (RatFunc k')).injective ((algebraMap (RatFunc k') (HR.MarkedLineTower l a)).injective h)

theorem cM_mul (x y : k') : HR.cM l a (x * y) = HR.cM l a x * HR.cM l a y := by
  simp [HR.cM, map_mul]

theorem cM_sub (x y : k') : HR.cM l a (x - y) = HR.cM l a x - HR.cM l a y := by
  simp [HR.cM, map_sub]

theorem cM_pow (x : k') (m : ℕ) : HR.cM l a (x ^ m) = HR.cM l a x ^ m := by
  simp [HR.cM, map_pow]

theorem cM_zero : HR.cM l a (0 : k') = 0 := by simp [HR.cM]

end CrossRatioConstants
end G
end PadicSections
