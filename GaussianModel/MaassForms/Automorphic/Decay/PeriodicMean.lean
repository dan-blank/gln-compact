import Mathlib

namespace Maass.Automorphic.Decay
open Filter Topology MeasureTheory Set Function
variable {f g : ℝ → ℝ} {c d T : ℝ}

def HasMean (f : ℝ → ℝ) (c : ℝ) : Prop := ∃ P : ℝ → ℝ, (∀ x, HasDerivAt P (f x) x) ∧ ∃ B, ∀ x, |P x - c * x| ≤ B

namespace HasMean

theorem add (h : HasMean f c) (k : HasMean g d) : HasMean (fun x => f x + g x) (c + d) := by
  obtain ⟨P, p, B, h⟩ := h
  obtain ⟨Q, q, C, k⟩ := k
  exact ⟨fun x => P x + Q x, fun x => (p x).add (q x), B + C, fun x => by have := h x; have := k x; grind⟩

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
