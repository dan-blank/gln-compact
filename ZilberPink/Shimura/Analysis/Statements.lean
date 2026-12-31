import ZilberPink.Shimura.Reduction
import ZilberPink.Siegel.PointCounting.Statement
import ZilberPink.Shimura.LieTheory.Statements
import ZilberPink.Siegel.ModularFormStatements
import ZilberPink.Siegel.AxSchanuel.Defs
set_option autoImplicit false
noncomputable section
namespace ShimuraZilberPink.Analysis₂
open Matrix Complex Filter Topology Metric
open SiegelZilberPink (Par ex)
open SiegelZilberPink.AxSchanuelOnArc (UpperHalfPlaneSet₃ kap MatrixAnalyticOnNhd entrywiseDirectionalDeriv AlgOn)

section
variable (D : LieLatticeDatum)
def zc (γ : IntegralGL₃ D.n) : SquareMatrix₁₁ D.n ℂ := γ.1.map (Int.cast : ℤ → ℂ)
variable {D}
end

end ShimuraZilberPink.Analysis₂
