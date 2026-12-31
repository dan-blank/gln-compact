import ArtinConjecture.GaloisFields.TraceFormula.RelativeTraceFormula.GeometricSide
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers

def SlMin : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (n j : ℕ), BaseField k → ∃ M₁ : ℝ, ∀ M₀ ≥ M₁, ∃ κ₀, ∀ κ ≥ κ₀,
  ∀ l (Φa : RamanujanSelberg.G k (2 * n + 1) → ℂ), Arch l κ Φa → ∀ M, M₀ < M → M < 2 * M₀ → ∀ Φf B (Lv : ℕ) y, 1 ≤ B →
    (∀ s s' : RamanujanSelberg.G k (2 * n + 1), g.InAdelicSymmetricSpace s → g.InAdelicSymmetricSpace s' → (∀ w, cpt w s = cpt w s') → Φf s = Φf s') →
    Size g Φf B Lv y → ∀ r ∈ Finset.Icc 1 n,
    ∀ t : ValuationSlice k, slice g _ r (Φa * Φf) M t ≠ 0 → (y r)⁻¹ ≤ t.Q

def SlCnt : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (n j : ℕ), BaseField k → ∃ O' M₁ : ℝ, ∀ M₀ ≥ M₁, ∃ κ₀, ∀ κ ≥ κ₀,
  ∀ l (Φa : RamanujanSelberg.G k (2 * n + 1) → ℂ), Arch l κ Φa → ∀ M, M₀ < M → M < 2 * M₀ → ∃ C : ℝ, ∀ Φf B (Lv : ℕ) y, 1 ≤ B →
    (∀ s s' : RamanujanSelberg.G k (2 * n + 1), g.InAdelicSymmetricSpace s → g.InAdelicSymmetricSpace s' → (∀ w, cpt w s = cpt w s') → Φf s = Φf s') →
    Size g Φf B Lv y → ∀ r ∈ Finset.Icc 1 n,
    ∀ x ≥ (1 : ℝ), {t : ValuationSlice k | slice g _ r (Φa * Φf) M t ≠ 0 ∧ t.Q ≤ x}.Finite ∧
      ({t : ValuationSlice k | slice g _ r (Φa * Φf) M t ≠ 0 ∧ t.Q ≤ x}.ncard : ℝ) ≤ C * (Lv * x) ^ O'

end ArtinGalois.AutomorphicHeckeAnalysis
namespace ArtinGaloisProofs.SliceMinorEstimates
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers

theorem Q_nonneg {k : Fld} [NumberField k] [IsCMField k] (t : ValuationSlice k) : 0 ≤ t.Q := by
  unfold ValuationSlice.Q Finsupp.prod
  exact Finset.prod_nonneg fun v _ => zpow_nonneg (by unfold RamanujanSelberg.q; positivity) _

theorem bound_mono {C C' O O' X : ℝ} (hX : 1 ≤ X) (hC : C ≤ C') (hC' : 0 ≤ C') (hO : O ≤ O') :
    C * X ^ O ≤ C' * X ^ O' :=
  (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (by linarith) _)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX hO) hC')

end ArtinGaloisProofs.SliceMinorEstimates
