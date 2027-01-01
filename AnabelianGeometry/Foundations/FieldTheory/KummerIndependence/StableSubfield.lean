import Mathlib
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G
namespace SUnitExceptionalSet

open KummerReductionSourceData HE Polynomial

variable {F : Type} [Field F]

instance isAlgebraic_over_kz (p : ℕ) : Algebra.IsAlgebraic (kz (F := F) p) (Cl (RatFunc F)) :=
  Algebra.IsAlgebraic.tower_top (K := RatFunc F) _

instance normal_over_kz (p : ℕ) : Normal (kz (F := F) p) (Cl (RatFunc F)) := by
  rw [normal_iff]
  intro x
  exact ⟨Algebra.IsIntegral.isIntegral x, IsAlgClosed.splits _⟩

end SUnitExceptionalSet
end G
end PadicSections
