import Mathlib
import AnabelianGeometry.Foundations.Families.ArtinSchreier.OddPrimes

noncomputable section

namespace PadicSections
namespace G
namespace GaussSumProductNonzero

variable {F : Type} [Field F] [Fintype F] {ψ : F → AlgebraicClosure ℚ}

lemma sum_psi (h0 : ψ 0 = 1) (hadd : ∀ a b, ψ (a + b) = ψ a * ψ b) (hne : ∃ a, ψ a ≠ 1) :
    ∑ b : F, ψ b = 0 := by
  obtain ⟨c, hc⟩ := hne
  have h : ∑ b : F, ψ b = ψ c * ∑ b : F, ψ b := by
    rw [Finset.mul_sum]
    exact (Fintype.sum_equiv (Equiv.addLeft c) _ _ (fun b => by simp [hadd])).symm
  have h2 : (1 - ψ c) * ∑ b : F, ψ b = 0 := by rw [sub_mul, one_mul, ← h, sub_self]
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd (sub_eq_zero.mp h3).symm hc
  · exact h3

lemma sum_psi_mul (h0 : ψ 0 = 1) (hadd : ∀ a b, ψ (a + b) = ψ a * ψ b) (hne : ∃ a, ψ a ≠ 1)
    (a : F) (ha : a ≠ 0) : ∑ b : F, ψ (a * b) = 0 := by
  rw [← sum_psi h0 hadd hne]
  exact Fintype.sum_bijective _ (mulLeft_bijective₀ a ha) _ _ (fun _ => rfl)

lemma two_ne {p : ℕ} [CharP F p] (hp : p.Prime) (hp2 : p ≠ 2) : (2 : F) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : F) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff F p] at this
  rcases (Nat.dvd_prime Nat.prime_two).mp this with h1 | h1
  · exact hp.one_lt.ne' h1
  · exact hp2 h1

end GaussSumProductNonzero

end G
end PadicSections
