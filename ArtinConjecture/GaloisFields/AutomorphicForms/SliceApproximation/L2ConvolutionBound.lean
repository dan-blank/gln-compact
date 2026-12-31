import ArtinConjecture.GaloisFields.AutomorphicForms.SliceApproximation.Convolution
import ArtinConjecture.GaloisFields.Adeles.Unimodularity.Unitriangular
set_option autoImplicit false
set_option linter.unusedSectionVars false
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities MeasureTheory
open scoped ENNReal
noncomputable section
namespace ArtinGaloisProofs.SlicePoincareMembership
variable {k : Type} [Field k] [NumberField k] {r : ℕ}

instance borel_aux : BorelSpace (AdelicUpperUnipotent k r) := ⟨rfl⟩

instance cntGQ : Countable (RationalGeneralLinear k r) := by
  have : Countable (Matrix (Fin r) (Fin r) k) := inferInstanceAs (Countable (Fin r → Fin r → k))
  have : Countable (GL (Fin r) k) := Function.Injective.countable Units.val_injective
  have h : ((RationalGeneralLinear k r : Subgroup (RamanujanSelberg.G k r)) : Set (RamanujanSelberg.G k r)).Countable :=
    (Set.countable_range (Matrix.GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)))).mono fun x hx => MonoidHom.mem_range.1 hx
  exact h.to_subtype

theorem nu_fin (Z : Fix k r) : IsFiniteMeasure (Z.μU.restrict Z.DU) :=
  ⟨by rw [Measure.restrict_apply_univ, Z.one]; exact ENNReal.one_lt_top⟩

def AbsolutePeriodIntegral (Z : Fix k r) (A : RamanujanSelberg.G k r → ℂ) (g : RamanujanSelberg.G k r) : ℝ≥0∞ :=
  ∫⁻ u in Z.DU, ∑' a : RationalGeneralLinear k r, ‖A (u.1⁻¹ * a.1 * g)‖ₑ ∂Z.μU

end ArtinGaloisProofs.SlicePoincareMembership
