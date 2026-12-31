import ForMathlib.Growth.Scale

open Real

def OutsideFewPrimes (B : ℝ) (P : ℕ → Prop) : Prop :=
  ∃ N : ℕ, 0 < N ∧ log N ≤ B ∧ ∀ p, p.Prime → ¬ p ∣ N → P p

namespace OutsideFewPrimes

variable {B B' : ℝ} {P Q : ℕ → Prop}

theorem mono (h : OutsideFewPrimes B P) (le : B ≤ B') (imp : ∀ p, P p → Q p) :
    OutsideFewPrimes B' Q := by
  obtain ⟨N, pos, log_le, holds⟩ := h
  exact ⟨N, pos, log_le.trans le, fun p prime not_dvd => imp p (holds p prime not_dvd)⟩

theorem and (hP : OutsideFewPrimes B P) (hQ : OutsideFewPrimes B' Q) :
    OutsideFewPrimes (B + B') fun p => P p ∧ Q p := by
  obtain ⟨N, pos, log_le, hP⟩ := hP
  obtain ⟨N', pos', log_le', hQ⟩ := hQ
  refine ⟨N * N', by positivity, ?_, fun p prime not_dvd => ?_⟩
  · grw [Nat.cast_mul, log_mul (by positivity) (by positivity), log_le, log_le']
  · rw [prime.dvd_mul, not_or] at not_dvd
    exact ⟨hP p prime not_dvd.1, hQ p prime not_dvd.2⟩

theorem «forall» {ι : Type*} [Fintype ι] {B : ι → ℝ} {P : ι → ℕ → Prop}
    (h : ∀ i, OutsideFewPrimes (B i) (P i)) : OutsideFewPrimes (∑ i, B i) fun p => ∀ i, P i p := by
  choose N pos log_le holds using h
  refine ⟨∏ i, N i, Finset.prod_pos fun i _ => pos i, ?_, fun p prime not_dvd i => ?_⟩
  · grw [Nat.cast_prod, log_prod fun i _ => mod_cast (pos i).ne', log_le]
  · exact holds i p prime (mt (·.trans (Finset.dvd_prod_of_mem N (Finset.mem_univ i))) not_dvd)

end OutsideFewPrimes
