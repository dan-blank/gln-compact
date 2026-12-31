import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part24
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ZariskiDensity.HyperellipticTower
import AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.C
open Filter IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.O ProPGrothendieck.CurveTowers.R AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Multiplicative Polynomial
open AbsoluteGrothendieck.L0 (Qb)

theorem norm_pow_sub_le_inv_and_valuation_pow {p : ℕ} [hp : Fact p.Prime] {a β : Qb p} {m e r : ℕ} (i : ℕ) (h : HasValuationEq a (m / e)) (h' : ‖β ^ p ^ r - a‖ ≤ ‖a‖ / p) :
    ‖β ^ p ^ r - a‖ ≤ (p : ℝ)⁻¹ ∧ HasValuationEq (β ^ p ^ i) ((p ^ i * m : ℕ) / (e * p ^ r : ℕ)) := by
  have p1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have a0 : 0 < ‖a‖ := h ▸ Real.rpow_pos_of_pos (by linarith) _
  have a1 : ‖a‖ ≤ 1 := by rw [h]; simpa using (prime_rpow_neg_le_rpow_neg_iff (p := p) (y := 0)).2 (by positivity)
  refine ⟨h'.trans (by rw [inv_eq_one_div]; gcongr), ?_⟩
  rw [HasValuationEq, ← pow_left_inj₀ (norm_nonneg _) (by positivity) (pow_ne_zero r hp.out.ne_zero), ← norm_pow, pow_right_comm, norm_pow, c2_eq (h'.trans_lt (div_lt_self a0 p1)), h, prime_rpow_neg_pow, prime_rpow_neg_pow]
  congr 2
  push_cast
  field_simp

theorem co_j {p : ℕ} (hp : 1 < p) (k n : ℕ) : ∃ j, k + 3 ≤ j ∧ (n + 3) * p < p ^ j ∧ (n + 3 : ℝ) ≤ (p ^ j - p) / (p - 1) := by
  obtain ⟨j, a, b⟩ : ∃ j, k + 3 ≤ j ∧ (n + 3) * p + p < p ^ j := ⟨k + 3 + ((n + 3) * p + p), by omega, lt_of_le_of_lt (by omega) (Nat.lt_pow_self hp)⟩
  have p1 : (1 : ℝ) < p := by exact_mod_cast hp
  have : ((n + 3) * p + p : ℝ) < p ^ j := by exact_mod_cast b
  exact ⟨j, a, by omega, by rw [le_div_iff₀ (by linarith)]; nlinarith [n.cast_nonneg (α := ℝ)]⟩

end ProPGrothendieck.CurveTowers.C
