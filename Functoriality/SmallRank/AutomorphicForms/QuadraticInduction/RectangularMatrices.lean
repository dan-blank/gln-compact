import Functoriality.SmallRank.RealGroups.GodementSections.GaugeCalculus
import Functoriality.SmallRank.RealGroups.GodementSections.FiniteDifferences
import Functoriality.SmallRank.RealGroups.GodementSections.JacquetIntegral
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal Kronecker
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealFunctoriality.RectangularMatrixCoordinates
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr SymplecticTransfer ArchimedeanWhittakerTheory.GodementSections ArchimedeanWhittakerTheory.Jac ArchimedeanWhittakerTheory.GaugeTorusIntegral ArchimedeanWhittakerTheory.SchwartzFiniteDifferences
variable {𝕜 : Type} [RCLike 𝕜] {n m : ℕ}

theorem norm_det_Jn_eq_one (n : ℕ) : ‖(Jn n 𝕜).val.det‖ = 1 := by
  have e : (Jn n 𝕜).val.det * (Jn n 𝕜).val.det = 1 := by
    rw [← det_mul, ← Units.val_mul, Jn_mul_self_eq_one]; simp
  have : ‖(Jn n 𝕜).val.det‖ * ‖(Jn n 𝕜).val.det‖ = 1 := by rw [← norm_mul, e]; simp
  nlinarith [norm_nonneg (Jn n 𝕜).val.det]
end TotallyRealFunctoriality.RectangularMatrixCoordinates
end
end
