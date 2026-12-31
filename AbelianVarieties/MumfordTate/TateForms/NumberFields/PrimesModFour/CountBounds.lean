import AbelianVarieties.MumfordTate.TateForms.NumberFields.PrimesModFour.LowerBound

open Filter

namespace MumfordTateTateForms.VJ

theorem primes4 : ∃ C : ℕ, ∀ᶠ X : ℕ in atTop, (X : ℝ) ≤ C * Real.log X * (((Finset.Icc X (2 * X)).filter (· % 4 = 1)).filter Nat.Prime).card := by
  refine ⟨60, ?_⟩
  filter_upwards [eventually_ge_atTop (10 ^ 14)] with X hX
  have := MumfordTateTateForms.CharacterModFourSums.le_log_mul_card_primesModFourUpTo X hX
  push_cast
  exact this

end MumfordTateTateForms.VJ
