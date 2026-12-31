import ArtinConjecture.GaloisFields.AutomorphicForms.SliceApproximation.L2ConvolutionBound
import ArtinConjecture.GaloisFields.AutomorphicForms.SpectralKernel.WhittakerCoefficientLinear
set_option autoImplicit false
set_option linter.unusedSectionVars false
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities MeasureTheory
open scoped ENNReal
noncomputable section
namespace ArtinGaloisProofs.SlicePoincareMembership
variable {k : Type} [Field k] [NumberField k] {r : ℕ}

def RationalTranslateSum (A : RamanujanSelberg.G k r → ℂ) (u : AdelicUpperUnipotent k r) (x : RamanujanSelberg.G k r) : ℂ := ∑' a : RationalGeneralLinear k r, A (u.1⁻¹ * a.1 * x)

theorem chi_enorm (Z : Fix k r) (u : RamanujanSelberg.G k r) : ‖(Z.χ u : ℂ)‖ₑ = 1 := by
  rw [← ofReal_norm_eq_enorm, ArtinGaloisProofs.SpectralMeasureMeasurability.chi_norm]; simp

end ArtinGaloisProofs.SlicePoincareMembership
