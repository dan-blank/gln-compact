import Mathlib
import AnabelianGeometry.Foundations.Curves.FundamentalGroups.ConjugationAction.InvolutionIsMinusOne
import AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.Statements

noncomputable section

open Polynomial

namespace PadicSections
namespace K
namespace S3FrobA

open LiftFamilyAction

section Pts
variable {K F : Type} [Field K] [Field F] [Algebra K F] {f : K[X]}

theorem symm_c {C : KCurve K F f} {s : B.ConstantPreservingAut₃ K F} {τ : K ≃+* K} (hs : C.Lifts τ s.σ) (c : K) :
    s.σ.symm (algebraMap K F (τ c)) = algebraMap K F c := by
  rw [RingEquiv.symm_apply_eq, hs.1]

end Pts

end S3FrobA
end K
end PadicSections

end
