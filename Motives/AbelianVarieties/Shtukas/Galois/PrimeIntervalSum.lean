import GaussianModel.Foundations.Motives.ClassicalTheorems.Main
import Motives.AbelianVarieties.Primes

namespace ShtukaTheory
open Finset Real
open AbelianMotives (logPrime pWeight logPrime_pos exp_logPrime logWindow mem_logWindow)

namespace Galois

theorem pWeight_eq (p : Nat.Primes) : pWeight p = logPrime p * exp (-logPrime p) := by
  rw [exp_neg, exp_logPrime]; rfl

theorem pWeight_nonneg (p : Nat.Primes) : 0 ≤ pWeight p := by
  rw [pWeight_eq]; exact mul_nonneg (logPrime_pos p).le (exp_pos _).le

end Galois
open Galois

theorem sum_pWeight : ∃ C : ℝ, 0 < C ∧ ∀ (a b : ℝ) (s S : Finset Nat.Primes),
    0 ≤ a → a ≤ b → b ≤ a + 2 → (∀ p ∈ s, a ≤ logPrime p ∧ logPrime p ≤ b) →
    (∀ p ∉ S, a < logPrime p → logPrime p < b → p ∈ s) →
    |∑ p ∈ s, pWeight p - (b - a)| ≤ C * exp (-a / 5) + (∑ p ∈ S, logPrime p) * exp (-a) := by
  classical
  obtain ⟨C, C0, hC⟩ := GaussianFoundations.Motives.primeWeights.out
  refine ⟨C, C0, fun a b s S a0 ab _ sub sup => ?_⟩
  let T := (S \ s).filter fun p => a < logPrime p ∧ logPrime p < b
  have h : |∑ p ∈ s ∪ T, pWeight p - (b - a)| ≤ C * exp (-a / 4) := hC a b (s ∪ T) ab
    (fun p hp => by
      by_cases m : p ∈ s
      · exact mem_union_left _ m
      · exact mem_union_right _ (mem_filter.2 ⟨mem_sdiff.2 ⟨by_contra fun n => m (sup p n hp.1 hp.2), m⟩, hp⟩))
    fun p hp => (mem_union.1 hp).elim (sub p) fun m => ⟨(mem_filter.1 m).2.1.le, (mem_filter.1 m).2.2.le⟩
  rw [sum_union (disjoint_left.2 fun p m n => (mem_sdiff.1 (mem_filter.1 n).1).2 m), abs_le] at h
  have n := sum_nonneg (s := T) fun p _ => pWeight_nonneg p
  have u : ∑ p ∈ T, pWeight p ≤ (∑ p ∈ S, logPrime p) * exp (-a) := by
    rw [sum_mul]
    refine (sum_le_sum fun p hp => ?_).trans (sum_le_sum_of_subset_of_nonneg ((filter_subset ..).trans sdiff_subset)
      fun p _ _ => mul_nonneg (logPrime_pos p).le (exp_pos _).le)
    rw [pWeight_eq]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith [(mem_filter.1 hp).2.1])) (logPrime_pos p).le
  have e : C * exp (-a / 4) ≤ C * exp (-a / 5) := mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) C0.le
  rw [abs_le]; constructor <;> linarith [h.1, h.2]

end ShtukaTheory
