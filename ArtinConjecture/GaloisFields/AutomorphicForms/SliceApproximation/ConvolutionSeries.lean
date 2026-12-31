import ArtinConjecture.GaloisFields.AutomorphicForms.SliceApproximation.RationalSums
set_option autoImplicit false
set_option linter.unusedSectionVars false
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities MeasureTheory
open scoped ENNReal
noncomputable section
namespace ArtinGaloisProofs.SlicePoincareMembership
variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem P_le (Z : Fix k r) (A : RamanujanSelberg.G k r → ℂ) (x : RamanujanSelberg.G k r) : ‖Z.P A x‖ₑ ≤ AbsolutePeriodIntegral Z A x := by
  refine le_trans (enorm_integral_le_lintegral_enorm _) (lintegral_mono fun u => ?_)
  rw [enorm_mul, chi_enorm, mul_one]
  exact enorm_tsum_le_tsum_enorm

set_option synthInstance.maxHeartbeats 200000 in
theorem P_meas (Z : Fix k r) (A : RamanujanSelberg.G k r → ℂ) (hA : Continuous A) : StronglyMeasurable (Z.P A) := by
  have := nu_fin Z
  have : SFinite (Z.μU.restrict Z.DU) := inferInstance
  have h1 : Measurable fun p : RamanujanSelberg.G k r × AdelicUpperUnipotent k r => RationalTranslateSum A p.2 p.1 := by
    refine Measurable.tsum fun a => ?_
    refine (hA.comp ?_).measurable
    exact ((continuous_subtype_val.comp continuous_snd).inv.mul continuous_const).mul continuous_fst
  have h2 : Measurable fun p : RamanujanSelberg.G k r × AdelicUpperUnipotent k r => (Z.χ p.2.1 : ℂ) :=
    ((ArtinGaloisProofs.SpectralMeasureMeasurability.chi_cont Z).comp continuous_snd).measurable
  exact StronglyMeasurable.integral_prod_right (f := fun x u => RationalTranslateSum A u x * Z.χ u.1)
    (h1.mul h2).stronglyMeasurable

end ArtinGaloisProofs.SlicePoincareMembership
