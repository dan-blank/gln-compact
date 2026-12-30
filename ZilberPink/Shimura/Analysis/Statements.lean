import ZilberPink.Shimura.Counting.Statements
import ZilberPink.Shimura.LieTheory.Statements
import ZilberPink.Shimura.SpecialSubdomains.Statements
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
def sl (γ : IntegralGL₃ D.n) (k : ℕ) (f : CoordVector D.n ℝ → ℂ) (y : CoordVector D.n ℝ) : ℂ := f (act γ y) / D.canonicalAutomorphyFactor (zc D γ) y ^ k
variable {D}
end

end ShimuraZilberPink.Analysis₂
