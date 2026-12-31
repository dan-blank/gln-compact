import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.SecondLemmas.Part06

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
open IntermediateField ProPGrothendieck.CurveTowers Multiplicative
open AbsoluteGrothendieck.L0 (Qb)

theorem norm_prime_pos_and_lt_one (p : ℕ) [hp : Fact p.Prime] : 0 < ‖(p : Qb p)‖ ∧ ‖(p : Qb p)‖ < 1 := by
  have e : ‖(p : Qb p)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) p]
    exact (PadicAlgCl.norm_extends p _).trans Padic.norm_p
  rw [e]
  exact ⟨inv_pos.2 (Nat.cast_pos.2 hp.out.pos), inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hp.out.one_lt)⟩

end ProPGrothendieck.MotivicMarkedExtensions.T1.H
