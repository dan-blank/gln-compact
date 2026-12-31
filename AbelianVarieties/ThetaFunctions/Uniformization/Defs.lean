import AbelianVarieties.ThetaFunctions.Computability.Primes
import AbelianVarieties.ThetaFunctions.Galois.PowerFixes
import AbelianVarieties.ThetaFunctions.Exponential.EtaleChart
import AbelianVarieties.ThetaFunctions.ThetaModel.Defs

open Five ThetaGeometricPoints AnalyticThetaSeries.K ThetaAlgebraization ConjugateThetaModels Matrix CategoryTheory AlgebraicGeometry
noncomputable section
namespace ThetaUniformization.UniformizationLemmas

variable {K M : Fld} {e : Qb →+* ℂ} {ε : ℚ → Qb} {g : ℕ}

abbrev Cx (A : AbVar K) (e : Qb →+* ℂ) := AdditiveValuedPoints A (e.comp (algebraMap K Qb))

end ThetaUniformization.UniformizationLemmas

end
