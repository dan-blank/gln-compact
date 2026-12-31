import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.OperatorOnSeriesKey

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical ComplexConjugate Pointwise ENNReal NNReal ContDiff

noncomputable section
namespace GeneralLinearForms.Steinberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.AdelicAnalysis (ra)
open GeneralLinearForms.WhittakerRays (act IsUnramifiedCharacterOff)
open GeneralLinearForms.ConverseTheoremPreliminaries (HasAddCharConductorMaximalIdeal Eqv InJ chi IsTrivialOffPlaces Cong)
open GeneralLinearForms.Main.Top
open scoped Matrix.Norms.Operator
namespace Key
open Base

lemma arith (Cp Co Cs Cb : ℝ) (hp : 0 ≤ Cp) (a z : ℝ≥0∞) (ha : a ≠ ⊤) (hz : z ≠ ⊤) : ∃ K ≥ (0 : ℝ), ∀ (w : ℂ) (B H e Q : ℝ) (N S V : ℝ≥0∞), 0 ≤ B → 1 ≤ H → 0 ≤ Q →
    ‖w‖ₑ ^ 2 ≤ .ofReal (Cp * B * H * Real.exp e) * N ^ 2 → N ≤ a * (.ofReal (Co * Q) * (z * S)) → S ^ 2 ≤ .ofReal Cs * V → .ofReal B * V ≤ .ofReal Cb →
    ‖w‖ ≤ K * H * Real.exp (e / 2) * Q := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0, .ofReal Cp * (a * .ofReal Co * z) ^ 2 * .ofReal Cs * .ofReal Cb = (K : ℝ≥0∞) :=
    ⟨_, (ENNReal.coe_toNNReal (by finiteness)).symm⟩
  refine ⟨√K, Real.sqrt_nonneg _, fun w B H e Q N S V hB hH hQ h1 h2 h3 h4 => ?_⟩
  have h0 : 0 ≤ H := by linarith
  have : ‖w‖ₑ ^ 2 ≤ K * .ofReal (H * Real.exp e * Q ^ 2) :=
    calc _ ≤ .ofReal (Cp * B * H * Real.exp e) * (a * (.ofReal (Co * Q) * (z * S))) ^ 2 := h1.trans (by gcongr)
      _ = .ofReal Cp * (a * .ofReal Co * z) ^ 2 * (.ofReal B * S ^ 2) * .ofReal (H * Real.exp e * Q ^ 2) := by
        rw [mul_assoc (Cp * B), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hp, ENNReal.ofReal_mul' hQ,
          ENNReal.ofReal_mul' (sq_nonneg Q), ENNReal.ofReal_pow hQ]; ring
      _ ≤ .ofReal Cp * (a * .ofReal Co * z) ^ 2 * (.ofReal Cs * .ofReal Cb) * .ofReal (H * Real.exp e * Q ^ 2) := by
        gcongr _ * ?_ * _
        calc _ ≤ .ofReal B * (.ofReal Cs * V) := by gcongr
          _ ≤ _ := by rw [mul_left_comm]; gcongr
      _ = _ := by rw [← hK]; ring
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (this.trans ?_)
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt K.coe_nonneg, ← Real.exp_nat_mul, show ((2 : ℕ) * (e / 2) : ℝ) = e by push_cast; ring, mul_assoc, mul_assoc, mul_assoc]
  gcongr
  nlinarith

lemma exists_eta : ∃ η : ℝ → ℂ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ ∀ s, |s| ≤ 1 → η s = 1 := by
  let f : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  exact ⟨fun s => f s, ofRealCLM.contDiff.comp f.contDiff, f.hasCompactSupport.comp_left ofReal_zero,
    fun s h => by simp only []; rw [f.one_of_mem_closedBall (by simpa using h), ofReal_one]⟩
end Key
open Base Key

end GeneralLinearForms.Steinberg
