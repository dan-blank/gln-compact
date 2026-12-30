import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.ZeroEstimate.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.TranscendenceArgument.MinimalPrimeChain

open IsogenyEstimate.TranscendenceArgument IsogenyEstimate.TranscendenceArgument.Z

theorem chain (I : ℕ → Ideal Pol) (q : Ideal Pol) (hmono : ∀ r < 9, I r ≤ I (r + 1))
    (hbad : ∀ r < 9, ¬ ∃ p : Ideal Pol, p ∈ (I r).minimalPrimes ∧ I (r + 1) ≤ p ∧ p ≤ q) :
    ∀ n ≤ 9, ∀ P ∈ (I n).minimalPrimes, P ≤ q →
      ∃ s : LTSeries (PrimeSpectrum Pol), s.length = n ∧ s.last.asIdeal = P := by
  intro n
  induction n with
  | zero =>
    intro _ P hP _
    exact ⟨RelSeries.singleton _ ⟨P, hP.1.1⟩, rfl, rfl⟩
  | succ n ih =>
    intro hn P hP hPq
    have : P.IsPrime := hP.1.1
    obtain ⟨P', hP', hP'P⟩ :=
      Ideal.exists_minimalPrimes_le ((hmono n (by omega)).trans hP.1.2)
    by_cases heq : P' = P
    · exact absurd ⟨P', hP', heq ▸ hP.1.2, hP'P.trans hPq⟩ (hbad n (by omega))
    · obtain ⟨s, hs, hsl⟩ := ih (by omega) P' hP' (hP'P.trans hPq)
      have hlt : s.last < ⟨P, hP.1.1⟩ := by
        change s.last.asIdeal < P
        rw [hsl]
        exact lt_of_le_of_ne hP'P heq
      exact ⟨s.snoc ⟨P, hP.1.1⟩ hlt, by simp [hs], by simp⟩

end IsogenyEstimate.TranscendenceArgument.MinimalPrimeChain
