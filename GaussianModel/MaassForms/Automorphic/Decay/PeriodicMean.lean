import Mathlib

namespace Maass.Automorphic.Decay
open Filter Topology MeasureTheory Set Function
variable {f g : ℝ → ℝ} {c d T : ℝ}

def HasMean (f : ℝ → ℝ) (c : ℝ) : Prop := ∃ P : ℝ → ℝ, (∀ x, HasDerivAt P (f x) x) ∧ ∃ B, ∀ x, |P x - c * x| ≤ B

theorem hasMean_of_periodic (k : Continuous f) (p : Periodic f T) (z : T ≠ 0) : HasMean f ((∫ x in 0..T, f x) / T) := by
  have d x := (k.integral_hasStrictDerivAt 0 x).hasDerivAt
  have q : Periodic (fun t => (∫ x in 0..t, f x) - (∫ x in 0..T, f x) / T * t) T := fun t => by
    simp only [p.intervalIntegral_add_eq_add 0 t k.intervalIntegrable, zero_add]; field_simp; ring
  obtain ⟨B, b⟩ := (q.isBounded_of_continuous z
    ((continuous_iff_continuousAt.2 fun x => (d x).continuousAt).sub (by fun_prop))).exists_norm_le
  exact ⟨_, d, B, fun x => b _ ⟨x, rfl⟩⟩

namespace HasMean

theorem abs_le (h : HasMean f c) {C} (b : ∀ x, |f x| ≤ C) : |c| ≤ C := by
  obtain ⟨P, d, B, h⟩ := h
  by_contra! l
  obtain ⟨n, a⟩ := exists_nat_gt (2 * B / (|c| - C))
  rw [div_lt_iff₀ (by linarith)] at a
  have k := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (fun x _ => (d x).hasDerivWithinAt) (fun x _ => b x)
    (mem_univ 0) (mem_univ (n : ℝ))
  simp only [Real.norm_eq_abs, sub_zero, Nat.abs_cast] at k
  obtain e | e := abs_choice c <;> rw [e] at a <;> linarith [_root_.abs_le.1 (h 0), _root_.abs_le.1 (h n), _root_.abs_le.1 k]

theorem add (h : HasMean f c) (k : HasMean g d) : HasMean (fun x => f x + g x) (c + d) := by
  obtain ⟨P, p, B, h⟩ := h
  obtain ⟨Q, q, C, k⟩ := k
  exact ⟨fun x => P x + Q x, fun x => (p x).add (q x), B + C, fun x => by have := h x; have := k x; grind⟩

theorem neg (h : HasMean f c) : HasMean (fun x => -f x) (-c) := by
  obtain ⟨P, p, B, h⟩ := h
  exact ⟨fun x => -P x, fun x => (p x).neg, B, fun x => by have := h x; grind⟩

theorem unique (h : HasMean f c) (k : HasMean g d) (e : ∀ x, f x = g x) : c = d :=
  add_neg_eq_zero.1 (abs_nonpos_iff.1 ((h.add k.neg).abs_le (by simp [e])))

theorem zero : HasMean (fun _ => 0) 0 := ⟨fun _ => 0, fun x => hasDerivAt_const x 0, 0, by simp⟩

theorem sum {ι : Type} {f : ι → ℝ → ℝ} {c : ι → ℝ} (h : ∀ i, HasMean (f i) (c i)) (s : Finset ι) :
    HasMean (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, c i) := by
  induction s using Finset.cons_induction with
  | empty => exact zero
  | cons i s _ k => simpa only [Finset.sum_cons] using (h i).add k

theorem comp (h : HasMean f c) {a : ℝ} (z : a ≠ 0) (b : ℝ) : HasMean (fun x => f (a * x + b)) c := by
  obtain ⟨P, p, B, h⟩ := h
  refine ⟨fun x => P (a * x + b) / a, fun x => ?_, (B + |c * b|) / |a|, fun x => ?_⟩
  · simpa [z] using ((p _).comp x (((hasDerivAt_id x).const_mul a).add_const b)).div_const a
  · rw [div_sub' z, abs_div]; gcongr; have := h (a * x + b); grind

end HasMean

end Maass.Automorphic.Decay
