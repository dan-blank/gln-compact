import Mathlib
import AnabelianGeometry.Foundations.LocalFields.PrincipalUnits.RootsOfUnityNearOne
namespace PadicSections.G.CyclicCoverCharacterSums

theorem padicComplex_norm_two_eq_one {l : ℕ} [Fact l.Prime] (hl : l ≠ 2) : ‖(2 : ℂ_[l])‖ = 1 := by
  have hp : l.Prime := Fact.out
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two hl
  refine le_antisymm (by exact_mod_cast IsUltrametricDist.norm_natCast_le_one ℂ_[l] 2) ?_
  by_contra h
  push Not at h
  have e : (1 : ℂ_[l]) = 2 * ((k + 1 : ℕ) : ℂ_[l]) + -(l : ℂ_[l]) := by
    rw [congrArg (fun n : ℕ => (n : ℂ_[l])) hk]; push_cast; ring
  have := IsUltrametricDist.norm_add_le_max (2 * ((k + 1 : ℕ) : ℂ_[l])) (-(l : ℂ_[l]))
  rw [← e, norm_one, norm_neg, norm_mul] at this
  have h1 : ‖(2 : ℂ_[l])‖ * ‖((k + 1 : ℕ) : ℂ_[l])‖ < 1 :=
    calc _ ≤ ‖(2 : ℂ_[l])‖ * 1 := by gcongr; exact IsUltrametricDist.norm_natCast_le_one _ _
      _ < 1 := by rw [mul_one]; exact h
  exact absurd (this.trans_lt (max_lt h1 padicComplex_norm_prime_lt_one)) (lt_irrefl 1)

end PadicSections.G.CyclicCoverCharacterSums
