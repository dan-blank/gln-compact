import Mathlib
noncomputable section
namespace PadicSections.G.CyclicCoverCharacterSums

theorem padicComplex_norm_prime_lt_one {l : ℕ} [Fact l.Prime] : ‖(l : ℂ_[l])‖ < 1 := by
  have h := PadicComplex.norm_extends' (p := l) (l : ℚ_[l])
  rw [map_natCast, PadicComplex.coe_natCast, Padic.norm_p] at h
  rw [h]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : l.Prime).one_lt)

end PadicSections.G.CyclicCoverCharacterSums
