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

lemma ExpBoundedBelow.mono {f g : ℝ → ℂ} (hf : ExpBoundedBelow f) (h : ∀ t, ‖f t‖ ≤ ‖g t‖) : ExpBoundedBelow g := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun t => (hC t).trans (h t)⟩

lemma exp_neg_abs_log_mul_le {c : ℝ} (hc : 0 < c) (t : ℝ) : Real.exp (-(|Real.log c| * (1 + |t|))) ≤ c := by
  rw [← Real.le_log_iff_exp_le hc]
  have h1 := neg_abs_le (Real.log c)
  have h2 := mul_nonneg (abs_nonneg (Real.log c)) (abs_nonneg t)
  nlinarith

lemma ExpBoundedBelow.of_le {f : ℝ → ℂ} {c : ℝ} (hc : 0 < c) (h : ∀ t, c ≤ ‖f t‖) : ExpBoundedBelow f :=
  ⟨|Real.log c|, fun t => (exp_neg_abs_log_mul_le hc t).trans (h t)⟩

lemma ExpBoundedBelow.one : ExpBoundedBelow (fun _ => 1) := ExpBoundedBelow.of_le one_pos (fun _ => by simp)

lemma ExpBoundedBelow.prod {ι : Type} (S : Finset ι) (f : ι → ℝ → ℂ) (h : ∀ i ∈ S, ExpBoundedBelow (f i)) :
    ExpBoundedBelow (fun t => ∏ i ∈ S, f i t) := by
  induction S using Finset.induction_on with
  | empty => simpa using ExpBoundedBelow.one
  | insert a S ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma ExpBoundedBelow.pow {f : ℝ → ℂ} (hf : ExpBoundedBelow f) (n : ℕ) : ExpBoundedBelow (fun t => f t ^ n) := by
  induction n with
  | zero => simpa using ExpBoundedBelow.one
  | succ n ih => simpa only [pow_succ] using ih.mul hf

end AnalyticNumberTheory
