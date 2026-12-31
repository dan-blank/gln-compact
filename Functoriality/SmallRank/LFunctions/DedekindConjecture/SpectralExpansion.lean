import Functoriality.SmallRank.LFunctions.DedekindConjecture.LocalStatements
import Functoriality.SmallRank.LFunctions.DedekindConjecture.LatticeSpectralExpansion
import Functoriality.SmallRank.Adeles.GeneralLinearGroup.Basic
import Functoriality.SmallRank.AutomorphicForms.CuspidalSpectrum.SiegelSets
import Functoriality.SmallRank.AutomorphicForms.CuspidalSpectrum.Main
open MeasureTheory
open scoped Classical Matrix.Norms.Operator
open AutomorphicRepresentationsGL (Cusp)
open SimpleTraceFormula (SmI Gam AdelicUnipotentRadicals Triv IsLocallyConstantCompactSupport₂)
open RankinSelbergTheory (G ArchimedeanGL₃ GF)
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture
namespace LatticeSpectralExpansion
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem compactlySupported_tensorFunction {α : ArchimedeanGL₃ K n → ℂ} {A : GF K n → ℂ} (h : SmI α) (h' : IsLocallyConstantCompactSupport₂ A) : IsContinuousCompactSupport₇ (tf α A) :=
  have := (SimpleTraceFormula.soft K n).lgA
  have : T2Space (G K n) := inferInstance
  have : R1Space (G K n) := T2Space.r1Space
  ⟨(((SimpleTraceFormula.soft K n).smoothInverse α h).1.comp continuous_fst).mul (h'.1.continuous.comp continuous_snd),
    HasCompactSupport.intro (h.1.isCompact.prod h'.2) fun x hx => not_not.1 fun z =>
      hx ⟨subset_tsupport _ (mul_ne_zero_iff.1 z).1, subset_tsupport _ (mul_ne_zero_iff.1 z).2⟩⟩
theorem bd (h : SmoothingLinearBound) {c : ℝ} {μ : Measure (G K n)} {D} {α : ArchimedeanGL₃ K n → ℂ} {A : GF K n → ℂ} (s : IsHaarFundamentalDomainSetting c μ D)
    (hα : SmI α) (hA : IsLocallyConstantCompactSupport₂ A) : ∃ C : ℝ, ∀ f ∈ SymplecticTransfer.C2 (Gam K n c) (AdelicUnipotentRadicals K n) μ D, ∀ g,
      ‖∫ x, tf α A x * f (g * x) ∂μ‖ ≤ C * (eLpNorm f 2 (μ.restrict D)).toReal := by
  obtain ⟨U, -, hU⟩ := h K n c μ D α A s hα hA
  obtain ⟨C, -, hC⟩ := hU 0
  refine ⟨C, fun f hf g => ?_⟩
  have := (hC f hf).2.2 0 le_rfl (g * (RankinSelbergTheory.uI 1, 1)⁻¹)
  rwa [norm_iteratedFDeriv_zero, RankinSelbergTheory.lc, inv_mul_cancel_right] at this
end LatticeSpectralExpansion
end DedekindConjecture
