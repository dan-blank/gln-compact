import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.GrowthDescent.Statements
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.CosetVanishing
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.ProcyclicCosets
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.TwoEigenforms

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.GrowthDescent
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SecondMomentDistributions.MM
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section Group
variable {F : Type} [Group F] [TopologicalSpace F]

theorem continuous_mulAut_pow₆ {φ : MulAut F} (hφ : Continuous φ) (n : ℕ) :
    Continuous (φ ^ n : MulAut F) := by
  induction n with
  | zero =>
    have : ((φ ^ 0 : MulAut F) : F → F) = id := by funext x; simp
    rw [this]; exact continuous_id
  | succ n ih =>
    have : ((φ ^ (n + 1) : MulAut F) : F → F) = (φ ^ n : MulAut F) ∘ φ := by
      funext x; rw [pow_succ, MulAut.mul_apply]; rfl
    rw [this]; exact ih.comp hφ

end Group

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.GrowthDescent
