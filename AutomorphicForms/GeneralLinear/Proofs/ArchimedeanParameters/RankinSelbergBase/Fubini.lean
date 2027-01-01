import AutomorphicForms.GeneralLinear.ArchimedeanParameters.CutoffKernel
import AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.TestIntegral.Entire
import AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.GodementJacquet.PlaceByPlace
import AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.TestIntegral.Main

open Matrix MeasureTheory Filter
open scoped Topology ENNReal Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankinSelbergBaseFubini
open GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Proofs₂.ParameterTestIntegral GeneralLinearForms.Proofs₂.GodementJacquetLocalEquation
variable {𝕜 : Type} [RCLike 𝕜] {n r N : ℕ}

theorem cont_up (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {m n : ℕ} (h : m ≤ n) :
    Continuous (up (R := R) h) := by
  unfold up
  apply Continuous.units_map
  show Continuous fun g : Matrix (Fin m) (Fin m) R => (1 + inc R n m * (g - 1) * (inc R n m)ᵀ : Matrix (Fin n) (Fin n) R)
  fun_prop

end GeneralLinearForms.Proofs₂.RankinSelbergBaseFubini
