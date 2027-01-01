import AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.LastRowIntegration.HaarMeasure

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology NNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.LastRowIntegrationFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg

variable {𝕜 : Type} [RCLike 𝕜] {m n : ℕ}

theorem det_uni (g : GL (Fin n) 𝕜) (h : Uni g) : g.val.det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · exact Finset.prod_eq_one fun i _ => by rw [h i i le_rfl, if_pos rfl]
  · intro a b hab
    have hab' : b < a := hab
    rw [h a b hab'.le, if_neg hab'.ne']

def D (t : Fin n → 𝕜) : GL (Fin n) 𝕜 := gm (of.symm (diagonal t))
def wn (n : ℕ) (t : Fin n → 𝕜) : ℝ := ∏ i : Fin n, md (t i) ^ (2 * (i.val : ℝ) - n)
theorem wn_nonneg (t : Fin n → 𝕜) : 0 ≤ wn n t := Finset.prod_nonneg fun i _ => Real.rpow_nonneg (zero_le_modulus _) _

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) [μ.IsAddHaarMeasure]

def AA (ν : Measure (GL (Fin n) 𝕜)) (f : GL (Fin n) 𝕜 → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ o, ∫⁻ t, f (D t * o) * ENNReal.ofReal (wn n t) ∂(Measure.pi fun _ => μ) ∂ν
def BB (ν : Measure (GL (Fin m) 𝕜)) (f : GL (Fin (m + 1)) 𝕜 → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ y, ∫⁻ o, ∫⁻ t, f (up m.le_succ (D t * o) * eta y) * ENNReal.ofReal ((md (D t * o).val.det)⁻¹ * wn m t * (md (y (Fin.last m)))⁻¹)
    ∂(Measure.pi fun _ => μ) ∂ν ∂(Measure.pi fun _ => μ)

end GeneralLinearForms.Proofs₂.LastRowIntegrationFormula
