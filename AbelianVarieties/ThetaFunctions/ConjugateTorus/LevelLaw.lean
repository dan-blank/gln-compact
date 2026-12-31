import AbelianVarieties.ThetaFunctions.Polarisation.Basis
import AbelianVarieties.ThetaFunctions.ConjugateTorus.QuadraticFactor
import AbelianVarieties.ThetaFunctions.Algebraization.Morphisms
import AbelianVarieties.ThetaFunctions.EmbeddedTorus.Part02
import AbelianVarieties.ThetaFunctions.GeometricPoints.TorsionCount
import AbelianVarieties.ThetaFunctions.ComplexPoints.Main
import AbelianVarieties.ThetaFunctions.Algebraization.ProjectivePoints

namespace ConjugateThetaModels.J

open Matrix Five TorusPolarisation TorusPolarisation.T ThetaAlgebraization AnalyticThetaSeries.K Filter Topology ThetaTorsionValues
open scoped ComplexOrder
variable {g : ℕ} {Ω Ω' H N : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ}
  {G : AddSubgroup ((Fin g → ℂ) × V (Fin g))} {ϑ : (Fin g → ℂ) → ThetaIndex (Fin g) 4 → ℂ}

theorem nsmul_inv_natCast_smul₂ {E : Type} [AddCommGroup E] [Module ℝ E] {n : ℕ} (hn : n ≠ 0) (x : E) :
    n • (n : ℝ)⁻¹ • x = x := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.2 hn)]

end ConjugateThetaModels.J
