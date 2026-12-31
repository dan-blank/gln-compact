import GaussianModel.Ramanujan.Gaussian.Entropy.Gibbs
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
namespace RamanujanBound.Entropy
open Function Real
open scoped BigOperators

variable {Ω α β κ : Type*} [Fintype Ω] {k : Ω → α} {k' : Ω → β} {ε N : ℝ}

theorem given_le_of_choices (one : 1 ≤ N) (h : ∀ x, ∃ s : Finset α, s.card ≤ N ∧ ∀ y, k' y = k' x → k y ∈ s) : given k k' ≤ logb 2 N := by
  cases isEmpty_or_nonempty Ω
  · simpa [given, ent] using logb_nonneg one_lt_two one
  · simpa using given_le_of_weights (k := k) (k' := k') (N := N) (fun _ _ => 1) (by simp) (by simp) (by simpa using h)

private theorem logb_cast_nonneg (n : ℕ) : 0 ≤ logb 2 n := div_nonneg (log_natCast_nonneg n) (log_nonneg one_le_two)

theorem ent_le_of_mem {s : Finset α} (h : ∀ x, k x ∈ s) : ent k ≤ logb 2 s.card := by
  obtain _ | ⟨⟨x⟩⟩ := isEmpty_or_nonempty Ω
  · simpa [ent] using logb_cast_nonneg _
  · exact given_const k () ▸ given_le_of_choices (mod_cast Finset.card_pos.2 ⟨_, h x⟩) fun _ => ⟨s, le_rfl, fun y _ => h y⟩

theorem ent_le_card [Finite α] (k : Ω → α) : ent k ≤ logb 2 (Nat.card α) := by
  have := Fintype.ofFinite α
  simpa using ent_le_of_mem fun x => Finset.mem_univ (k x)

theorem given_le_add_given (k : Ω → α) (k' : Ω → β) (c : Ω → κ) : given k k' ≤ given k (fun x => (c x, k' x)) + given c k' :=
  given_pair k c k' ▸ given_mono (by simp +contextual) fun _ _ => id

theorem ent_mul_log_le [Nonempty Ω] (f : α → ℝ) (h : ∀ s : Finset α, ∑ a ∈ s, exp (-f a) ≤ exp N) : ent k * log 2 ≤ 𝔼 x, f (k x) + N := by
  classical
  have := given_le_of_weights (k := k) (k' := fun _ => ()) (fun a _ => exp (-f a)) (fun _ _ => exp_nonneg _) (fun _ => exp_pos _)
    fun _ => ⟨Finset.univ.image k, h _, by simp⟩
  simp only [given_const, logb, log_exp, ← Finset.expect_div, Finset.expect_neg_distrib] at this
  rw [← le_div_iff₀ (log_pos one_lt_two)]; linear_combination this

theorem entropy_le_sqrt_probability (E : Ω → Prop) : ent E ≤ 3 * √(pr E) := by
  classical
  by_cases h : ∃ x, E x; swap
  · simp [show E = fun _ => False by simpa [funext_iff] using h]
  obtain ⟨x, h⟩ := h
  have : Nonempty Ω := ⟨x⟩
  have q := sqrt_pos.2 (probability_pos x h)
  have := ent_mul_log_le (k := E) (N := √(pr E)) (fun e => if e then (√(pr E))⁻¹ else 0) fun s => by
    have : exp (-(√(pr E))⁻¹) ≤ √(pr E) := by rw [exp_neg, inv_le_comm₀ (exp_pos _) q]; linarith [add_one_le_exp (√(pr E))⁻¹]
    grw [Finset.sum_le_univ_sum_of_nonneg fun _ => exp_nonneg _, ← add_one_le_exp √_]; simpa
  rw [← probability_mul_eq_expect, ← div_eq_mul_inv, div_sqrt] at this
  nlinarith [log_two_gt_d9, ent_nonneg E]

theorem given_le_of_rare (E : Ω → Prop) (one : 1 ≤ N) (rare : pr E ≤ ε) (h : ∀ x y, ¬E x → ¬E y → k' x = k' y → k x = k y)
    (few : ∀ x, ∃ s : Finset α, s.card ≤ N ∧ ∀ y, k' y = k' x → k y ∈ s) : given k k' ≤ 3 * √ε + ε * logb 2 N := by
  classical
  have := logb_nonneg one_lt_two one
  grw [given_le_add_given k k' E, given_le_ent E, entropy_le_sqrt_probability, add_comm, ← rare]; gcongr
  cases isEmpty_or_nonempty Ω; · simp [given, ent, pr]
  have := given_le_of_weights (k := k) (k' := fun x => (E x, k' x)) (N := 1) (fun _ b => if b.1 then N⁻¹ else 1) (fun _ _ => by positivity)
    (fun _ => by positivity) fun x => by
      by_cases e : E x
      · exact (few x).imp fun s m => ⟨by simpa [e] using mul_inv_le_one_of_le₀ m.1 (by positivity), fun y f => m.2 y congr($f.2)⟩
      · exact ⟨{k x}, by simp [e], fun y => by simpa [e] using (h y x · e)⟩
  simp only [apply_ite (logb 2), logb_one, logb_inv, ← probability_mul_eq_expect] at this; linarith

end RamanujanBound.Entropy
