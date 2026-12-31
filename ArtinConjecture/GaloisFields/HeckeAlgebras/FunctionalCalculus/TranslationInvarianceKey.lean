import ArtinConjecture.GaloisFields.HeckeAlgebras.FunctionalCalculus.SmoothingCommutesKey
import ArtinConjecture.GaloisFields.Adeles.Unimodularity.Main
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.ClosedSpanOperatorsKey
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

instance borelG : BorelSpace (RamanujanSelberg.G k r) := ⟨rfl⟩

instance countGQ : Countable (RationalGeneralLinear k r) := by
  unfold RationalGeneralLinear
  exact (Set.countable_range _).to_subtype

instance measurableSMul_rationalPoints : MeasurableSMul (RationalGeneralLinear k r) (RamanujanSelberg.G k r) where
  measurable_const_smul c := (continuous_const_mul (c.1 : RamanujanSelberg.G k r)).measurable
  measurable_smul_const x := ((continuous_mul_const x).comp continuous_subtype_val).measurable

instance smulInvariantMeasure_rationalPoints (Z : Fix k r) : SMulInvariantMeasure (RationalGeneralLinear k r) (RamanujanSelberg.G k r) Z.μ := by
  have := Z.h
  exact ⟨fun c s hs => measure_preimage_mul Z.μ (c.1 : RamanujanSelberg.G k r) s⟩

theorem fd_mul_right (Z : Fix k r) (h : RamanujanSelberg.G k r) :
    IsFundamentalDomain (RationalGeneralLinear k r) ((· * h) '' Z.D) Z.μ := by
  have := Z.h
  have := (ArtinGalois.AdelicMeasuresSpectralDensities.zUni_holds k r Z).1
  refine Z.fd.image_of_equiv (Equiv.mulRight h) ?_ (Equiv.refl _) (fun γ x => ?_)
  · exact (measurePreserving_mul_right Z.μ h⁻¹).quasiMeasurePreserving
  · show (γ.1 * x) * h = γ.1 * (x * h)
    exact mul_assoc _ _ _

theorem lint_mul_right (Z : Fix k r) (f : RamanujanSelberg.G k r → ENNReal) (hf : ∀ (γ : RationalGeneralLinear k r) x, f (γ.1 * x) = f x) (h : RamanujanSelberg.G k r) :
    ∫⁻ x in Z.D, f (x * h) ∂Z.μ = ∫⁻ x in Z.D, f x ∂Z.μ := by
  have := Z.h
  have := (ArtinGalois.AdelicMeasuresSpectralDensities.zUni_holds k r Z).1
  rw [(measurePreserving_mul_right Z.μ h).setLIntegral_comp_emb (MeasurableEquiv.mulRight h).measurableEmbedding f Z.D]
  exact (fd_mul_right Z h).setLIntegral_eq Z.fd f (fun γ x => hf γ x)

theorem l2_inj (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) {u u' : RamanujanSelberg.G k r → ℂ} (hu : Z.L2 Sg u) (hu' : Z.L2 Sg u')
    (h : hu.2.2.2.toLp u = hu'.2.2.2.toLp u') : u = u' := by
  have := Z.h
  rw [MemLp.toLp_eq_toLp_iff] at h
  have hN : MeasurableSet {x | u x ≠ u' x} := (measurableSet_eq_fun hu.1.measurable hu'.1.measurable).compl
  have h0 : Z.μ ({x | u x ≠ u' x} ∩ Z.D) = 0 := by
    rw [← Measure.restrict_apply hN]; exact ae_iff.mp h
  have hinv : ∀ γ : RationalGeneralLinear k r, γ • {x | u x ≠ u' x} = {x | u x ≠ u' x} := by
    intro γ
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    show u ((γ⁻¹ : RationalGeneralLinear k r).1 * x) ≠ u' ((γ⁻¹ : RationalGeneralLinear k r).1 * x) ↔ u x ≠ u' x
    rw [hu.2.1, hu'.2.1]
  have h1 := Z.fd.measure_zero_of_invariant _ hinv h0
  exact (hu.1.ae_eq_iff_eq Z.μ hu'.1).mp (ae_iff.mpr h1)

end ArtinGaloisProofs.ClosedSpanOperatorsKey
