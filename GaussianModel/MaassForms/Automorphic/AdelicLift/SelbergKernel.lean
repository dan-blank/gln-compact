import GaussianModel.MaassForms.Automorphic.AdelicLift.HeckeOperators

noncomputable section
namespace Maass.Automorphic.Lift
open Adelic UpperHalfPlane Filter Topology MeasureTheory Set
open scoped MatrixGroups RealInnerProductSpace
variable {ℓ : ℕ} [Fact ℓ.Prime] {M : ℕ} (n : ¬ℓ ∣ M) {k : ℝ → ℝ} {f : ℍ → ℝ}

def bump (δ u : ℝ) : ℝ := expNegInvGlue (δ ^ 2 - u ^ 2)

theorem bump_eq_zero {δ u} (h : |δ| ≤ |u|) : bump δ u = 0 := expNegInvGlue.zero_of_nonpos (sub_nonpos.2 (sq_le_sq.2 h))

theorem test_bump (δ) : Test (bump δ) :=
  ⟨expNegInvGlue.contDiff.comp (by fun_prop), .intro (isCompact_closedBall 0 |δ|) fun u m => bump_eq_zero (le_of_lt (by simpa using m))⟩

end Maass.Automorphic.Lift
