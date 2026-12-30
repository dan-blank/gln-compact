module
public import AbcConjecture.NumberFields.ThetaHeights.ThetaRing.Coefficients.Expansion
public import AbcConjecture.NumberFields.ThetaHeights.ThetaRing.Series.Product
public import AbcConjecture.NumberFields.ThetaHeights.ThetaRing.Forms
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

open AbcNumberFields.Preliminaries₃

theorem seriesCoeff_eq_zero_of_isFormOfDegree {M : ℕ} (hM : 0 < M) {F : BaseRing g} {d : ℕ}
    (hF : IsThetaSeries ⊤ M F) (hd : IsFormOfDegree d F) {d' : ℕ} (h : d' ≠ d) (m : SiegelIndex g → ℤ) :
    seriesCoeff M d' m F = 0 := by
  obtain ⟨f, hf⟩ := hd
  set c : ℂ := ((d : ℂ) - d') * I with hc_def
  have hpt : ∀ v : ℝ × (SiegelIndex g → ℝ), coeffIntegrand M d' m F v =
      exp (c * v.1) * (f (baseMatrix (coeffPoint ((0 : ℝ), v.2))) *
        exp (-(2 * Real.pi * I * ∑ p, (m p : ℂ) * (v.2 p + coeffBase g p * I) / (M : ℂ) ^ 2))) := by
    intro v
    have hx := hf ⟨_, coeffPoint_mem v⟩
    have hext : smoothRing.extend F (coeffPoint v) = F.1 ⟨coeffPoint v, coeffPoint_mem v⟩ :=
      smoothRing.extend_coe F ⟨_, coeffPoint_mem v⟩
    have hexp : exp (c * v.1) = exp (v.1 * I) ^ d * exp (-(d' * v.1 * I)) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add, hc_def]
      congr 1
      ring
    rw [coeffIntegrand, hext, hx, hexp]
    have hb : baseMatrix (coeffPoint v) = baseMatrix (coeffPoint ((0 : ℝ), v.2)) := rfl
    change exp (v.1 * I) ^ d * f (baseMatrix (coeffPoint v)) * _ * _ = _
    rw [hb]
    ring
  have hθ : ∫ θ in Set.Icc (0 : ℝ) (2 * Real.pi), exp (c * θ) = 0 := by
    have hc : c ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (Nat.cast_injective.ne h.symm)) I_ne_zero
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.two_pi_pos.le,
      integral_exp_mul_complex hc]
    have h1 : exp (c * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_int_mul_two_pi_mul_I ((d : ℤ) - d'), hc_def]
      congr 1
      push_cast
      ring
    rw [h1]
    simp
  simp only [seriesCoeff, LinearMap.coe_mk, AddHom.coe_mk]
  refine mul_eq_zero_of_right _ ?_
  simp_rw [hpt]
  rw [MeasureTheory.Measure.volume_eq_prod, ← MeasureTheory.Measure.prod_restrict,
    MeasureTheory.integral_prod_mul (fun θ : ℝ => exp (c * θ)) (fun X : SiegelIndex g → ℝ =>
      f (baseMatrix (coeffPoint ((0 : ℝ), X))) *
        exp (-(2 * Real.pi * I * ∑ p, (m p : ℂ) * (X p + coeffBase g p * I) / (M : ℂ) ^ 2))), hθ, zero_mul]

end AbcNumberFields.ThetaHeights
