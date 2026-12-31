import ForMathlib.NumberTheory.ExplicitFormula.Proof.Defs
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

open Complex MeasureTheory Set Filter Topology
open scoped Real

namespace Science.ExplicitFormula

lemma SmallRight.mul {f g : ℂ → ℂ} (hf : SmallRight f) (hg : SmallRight g) :
    SmallRight fun s => f s * g s := by
  obtain ⟨C, hC, h⟩ := hf
  obtain ⟨D, hD, h'⟩ := hg
  refine ⟨C + D, by positivity, fun s hs => ?_⟩
  rw [norm_mul, add_mul, Real.exp_add]
  gcongr
  exacts [h s hs, h' s hs]

lemma hasDerivAt_Gammaℝ {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt Gammaℝ (Gammaℝ z * ((digamma (z / 2) - Real.log π) / 2)) z := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hz2 : 0 < (z / 2).re := by simpa using hz
  have hG := Gamma_ne_zero_of_re_pos hz2
  have hd : DifferentiableAt ℂ Gamma (z / 2) := by
    refine differentiableAt_Gamma _ fun m hm => ?_
    rw [hm] at hz2
    simp at hz2
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have d1 := (((hasDerivAt_id z).neg.div_const 2).const_cpow (c := (π : ℂ)) (Or.inl hπ))
  have d2 := hd.hasDerivAt.comp z ((hasDerivAt_id z).div_const 2)
  refine (d1.mul d2).congr_deriv ?_
  simp only [Gammaℝ_def, digamma_def, logDeriv_apply, ofReal_log Real.pi_pos.le, Pi.neg_apply,
    id, Function.comp]
  field_simp
  ring

end Science.ExplicitFormula
