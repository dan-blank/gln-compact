import ForMathlib.Analysis.Mellin.Laplace
later_mathlib

open Complex Filter FourierTransform MeasureTheory Set Topology
open scoped ContDiff Real SchwartzMap

def HasSmoothMean (w : ℝ → ℂ) (c : ℂ) : Prop :=
  ∀ p : ℝ → ℝ, ContDiff ℝ ∞ p → HasCompactSupport p →
    (∀ᶠ T in atTop, IntegrableOn (fun x => p x • w (T * x)) (Ioi 0)) ∧
      Tendsto (fun T => ∫ x in Ioi 0, p x • w (T * x)) atTop (𝓝 ((∫ x in Ioi 0, p x) • c))

namespace HasSmoothMean

variable {w w' : ℝ → ℂ} {c c' : ℂ}

theorem const (c : ℂ) : HasSmoothMean (fun _ => c) c := fun _ smooth compact =>
  have integrable := (smooth.continuous.integrable_of_hasCompactSupport compact).smul_const c
  ⟨.of_forall fun _ =>
    integrable.integrableOn, by simp only [integral_smul_const, tendsto_const_nhds]⟩

end HasSmoothMean
