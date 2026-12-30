import AbelianVarieties.ThetaFunctions.Algebraization.UniformizationDefs
import AbelianVarieties.ThetaFunctions.AlgebraicTheta.Defs
import AbelianVarieties.ThetaFunctions.Computability.Primes
import AbelianVarieties.ThetaFunctions.GeometricPoints.Defs

set_option linter.unusedSectionVars false
open Module Matrix AnalyticThetaSeries.K ThetaAlgebraization Five
noncomputable section
namespace ThetaUniformization.K

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {g r : ℕ}

abbrev Act (L : Fld) (n : Type) := Gal L →* AddMonoid.End (RationalVectorPair n ⧸ IntegralVectors₂ n)

end ThetaUniformization.K

end
