import ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralMeasure.PairMoments
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Filter MeasureTheory Topology
open scoped Classical ENNReal NNReal InnerProductSpace
noncomputable section
namespace ArtinGaloisProofs.HeckeSpectralMeasurePair
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities

def complexPhase {k : Type} [Field k] [NumberField k] (g : Dat k → ℂ) (y : Dat k) : ℂ :=
  if g y = 0 then 0 else g y / (‖g y‖ : ℂ)

theorem norm_phs_le_one {k : Type} [Field k] [NumberField k] (g : Dat k → ℂ) (y : Dat k) : ‖complexPhase g y‖ ≤ 1 := by
  unfold complexPhase; split_ifs with h
  · simp
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self (norm_ne_zero_iff.2 h)]

theorem measurable_phs {k : Type} [Field k] [NumberField k] {g : Dat k → ℂ} (hg : Measurable g) : Measurable (complexPhase g) :=
  Measurable.ite (measurableSet_eq_fun hg measurable_const) measurable_const
    (hg.div (Complex.measurable_ofReal.comp hg.norm))

theorem phs_mul_norm {k : Type} [Field k] [NumberField k] (g : Dat k → ℂ) (y : Dat k) :
    complexPhase g y * (‖g y‖ : ℂ) = g y := by
  unfold complexPhase; split_ifs with h
  · simp [h]
  · have hn : (‖g y‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h
    rw [div_mul_cancel₀ _ hn]

section mass
variable {k : Type} [Field k] [NumberField k] {r : ℕ} {Z : Fix k r} {Sg : Finset (RamanujanSelberg.Pl k)} [Z.μ.IsMulRightInvariant]
  [NeZero r] {Φ : ((PlaceCartanIndex Sg r → ℂ) → ℂ) → HS Z Sg →L[ℂ] HS Z Sg} {μ : HS Z Sg → Measure (PlaceCartanIndex Sg r → ℂ)}
  (hS : SpecOut (CartanHeckeOperator Z Sg) Φ μ) (a b : SphericalL2Submodule₂ Z Sg)
include hS

theorem int_mΦ {m : (PlaceCartanIndex Sg r → ℂ) → ℂ} (hm : IsBoundedMeasurable₃ m) (w : HS Z Sg) : ∫ x, m x ∂μ w = ⟪w, Φ m w⟫_ℂ := by
  have := inner_Phi hS boundedMeasurable_one₂ hm w
  rw [hS.1, ContinuousLinearMap.one_apply] at this
  rw [this]; simp

end mass
end ArtinGaloisProofs.HeckeSpectralMeasurePair
