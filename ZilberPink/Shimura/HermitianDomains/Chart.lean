import ZilberPink.Shimura.HermitianDomains.ConvexBall
import ZilberPink.Shimura.HermitianDomains.DerivationExponential
import ZilberPink.Shimura.HermitianDomains.RationalSubspaceSpans
import ZilberPink.Shimura.Counting.Statements
import ZilberPink.Shimura.LieTheory.Statements

set_option autoImplicit false
noncomputable section
namespace ShimuraZilberPink.L
open Matrix Complex Finset Topology
open NormedSpace (exp)
open scoped ComplexOrder
variable {n : ℕ} {D : LieLatticeDatum} {y y' b v : CoordVector D.n ℝ} {w ξ : CoordVector D.n ℂ}

theorem c_pts (h : y ∈ D.X) : y ∈ pts D.L := connectedComponentIn_subset _ _ h
theorem c_pos {M : SquareMatrix₁₁ n ℝ} (h : M.PosDef) : (M.map ofReal).PosDef := by
  obtain ⟨P, P', -, e, rfl, -⟩ := diag_ex h (T := 1) (by simp)
  have := congrArg ofRealHom.mapMatrix (mul_eq_one_comm.1 e)
  rw [map_mul, map_one] at this
  convert PosDef.conjTranspose_mul_self _ (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ this)) using 1
  ext i j
  simp [Matrix.mul_apply]
end ShimuraZilberPink.L
