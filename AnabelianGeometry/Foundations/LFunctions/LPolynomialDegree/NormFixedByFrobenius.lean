import Mathlib
import AnabelianGeometry.Foundations.LFunctions.LPolynomialDegree.PlaceOrbits

noncomputable section

namespace PadicSections
namespace G
namespace ResidueValueFrobenius

theorem pow_fix {M : Type} [CommMonoid M] (y : M) (Q d : ℕ) (hQ : 1 ≤ Q) (hy : y ^ (Q ^ d) = y) :
    (y ^ ((Q ^ d - 1) / (Q - 1))) ^ Q = y ^ ((Q ^ d - 1) / (Q - 1)) := by
  set e := (Q ^ d - 1) / (Q - 1)
  have hdvd : Q - 1 ∣ Q ^ d - 1 := by simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow Q 1 d
  have he : e * (Q - 1) = Q ^ d - 1 := Nat.div_mul_cancel hdvd
  have hQd : 1 ≤ Q ^ d := Nat.one_le_pow _ _ hQ
  have h1 : (y ^ e) ^ Q = y ^ e * y ^ (Q ^ d - 1) := by
    rw [← he, ← pow_mul, ← pow_add]; congr 1
    obtain ⟨r, rfl⟩ : ∃ r, Q = r + 1 := ⟨Q - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  rw [h1]
  rcases Nat.eq_zero_or_pos e with h0 | hpos
  · have : Q ^ d - 1 = 0 := by rw [← he, h0, zero_mul]
    rw [this, pow_zero, mul_one]
  · obtain ⟨e', he'⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    rw [he', pow_succ, mul_assoc, ← pow_succ', Nat.sub_add_cancel hQd, hy]

end ResidueValueFrobenius
end G
end PadicSections
