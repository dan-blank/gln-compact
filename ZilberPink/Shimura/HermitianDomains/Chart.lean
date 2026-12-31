import ZilberPink.Shimura.Defs
import ZilberPink.Shimura.HermitianDomains.FunctionalCalculus
import ZilberPink.Shimura.Reduction
import ZilberPink.Siegel.PointCounting.Statement
import ZilberPink.Siegel.ModularFormStatements
import ZilberPink.Shimura.LieTheory.Statements

set_option autoImplicit false
noncomputable section
namespace ShimuraZilberPink.L
open Matrix Complex Finset Topology
open NormedSpace (exp)
open scoped ComplexOrder
variable {n : ℕ} {D : LieLatticeDatum} {y y' b v : CoordVector D.n ℝ} {w ξ : CoordVector D.n ℂ}

theorem c_pos {M : SquareMatrix₁₁ n ℝ} (h : M.PosDef) : (M.map ofReal).PosDef := by
  obtain ⟨P, P', -, e, rfl, -⟩ := diag_ex h (T := 1) (by simp)
  have := congrArg ofRealHom.mapMatrix (mul_eq_one_comm.1 e)
  rw [map_mul, map_one] at this
  convert PosDef.conjTranspose_mul_self _ (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ this)) using 1
  ext i j
  simp [Matrix.mul_apply]
end ShimuraZilberPink.L
