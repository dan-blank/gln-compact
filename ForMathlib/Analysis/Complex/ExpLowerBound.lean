import Mathlib

noncomputable section
namespace AnalyticNumberTheory
open scoped Classical

def ExpBoundedBelow (f : ℝ → ℂ) : Prop := ∃ C : ℝ, ∀ t : ℝ, Real.exp (-(C * (1 + |t|))) ≤ ‖f t‖

lemma ExpBoundedBelow.mul {f g : ℝ → ℂ} (hf : ExpBoundedBelow f) (hg : ExpBoundedBelow g) : ExpBoundedBelow (fun t => f t * g t) := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  refine ⟨C + D, fun t => ?_⟩
  rw [norm_mul, show -((C + D) * (1 + |t|)) = -(C * (1 + |t|)) + -(D * (1 + |t|)) by ring, Real.exp_add]
  exact mul_le_mul (hC t) (hD t) (Real.exp_pos _).le (norm_nonneg _)

lemma exp_neg_abs_log_mul_le {c : ℝ} (hc : 0 < c) (t : ℝ) : Real.exp (-(|Real.log c| * (1 + |t|))) ≤ c := by
  rw [← Real.le_log_iff_exp_le hc]
  have h1 := neg_abs_le (Real.log c)
  have h2 := mul_nonneg (abs_nonneg (Real.log c)) (abs_nonneg t)
  nlinarith

lemma ExpBoundedBelow.of_le {f : ℝ → ℂ} {c : ℝ} (hc : 0 < c) (h : ∀ t, c ≤ ‖f t‖) : ExpBoundedBelow f :=
  ⟨|Real.log c|, fun t => (exp_neg_abs_log_mul_le hc t).trans (h t)⟩

lemma ExpBoundedBelow.one : ExpBoundedBelow (fun _ => 1) := ExpBoundedBelow.of_le one_pos (fun _ => by simp)

end AnalyticNumberTheory
