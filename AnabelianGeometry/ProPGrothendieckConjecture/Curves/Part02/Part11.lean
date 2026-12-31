import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part21
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasEighteen.Part02

noncomputable section
namespace ProPGrothendieck.CurveTowers.C
open Polynomial Finset ProPGrothendieck.CurveTowers.O ProPGrothendieck.CurveTowers.R AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal IsUltrametricDist
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {ω u A ρ y : ℂ_[p]} {κ : ℝ}
theorem c5_le1 {E : Type} [NormedField E] [IsUltrametricDist E] {a b : E} {n : ℕ} (n0 : n ≠ 0) (h : ‖a ^ n - b‖ ≤ 1) (o : ‖b‖ ≤ 1) : ‖a‖ ≤ 1 := by
  have := (norm_add_le_max _ _).trans (max_le h o)
  rwa [sub_add_cancel, norm_pow, pow_le_one_iff_of_nonneg (norm_nonneg _) n0] at this
theorem c5_pol {t g : ℕ → Qb p} {N : ℕ} (k : (p : ℝ)⁻¹ ≤ κ) (t1 : ∀ n, ‖t n‖ ≤ 1) (h : ∀ n, ‖t n ^ p ^ N - g n‖ ≤ κ) {ρ : Qb p} (r1 : ‖ρ‖ ≤ 1) (y1 : ‖y‖ ≤ 1) (r : ‖(ρ : ℂ_[p]) ^ p ^ N - y‖ ≤ κ) (M : ℕ) :
    ‖(((PowerSeries.trunc M (.mk t)).eval ρ : Qb p) : ℂ_[p])‖ ≤ 1 ∧ ‖(((PowerSeries.trunc M (.mk t)).eval ρ : Qb p) : ℂ_[p]) ^ p ^ N - ∑ n ∈ range M, g n * y ^ n‖ ≤ κ := by
  have e : (((PowerSeries.trunc M (.mk t)).eval ρ : Qb p) : ℂ_[p]) = ∑ n ∈ range M, (t n : ℂ_[p]) * ρ ^ n := by
    simp [← eval₂_id, PowerSeries.eval₂_trunc_eq_sum_range, PadicComplex.coe_eq]
  simp only [← PadicComplex.norm_extends, PadicComplex.coe_eq, map_sub, map_pow] at *
  have b := fun n => (norm_mul_le_right_of_norm_le_one (t1 n)).trans (norm_pow_le_one_of_norm_le_one₃ r1 n)
  rw [e]
  refine ⟨norm_sum_le_of_forall_le_of_nonneg zero_le_one fun n _ => b n, ?_⟩
  convert ultrametric_norm_add_le₃ ((norm_sum_pow_sub_sum_pow_le b N M).trans (by simpa using k)) (norm_sum_le_of_forall_le_of_nonneg (s := range M) ((norm_nonneg _).trans r) fun n _ =>
    ultrametric_norm_add_le₃ ((norm_mul_le_right_of_norm_le_one (norm_pow_le_one_of_norm_le_one₃ (t1 n) (p ^ N))).trans ((norm_pow_sub_pow_le_norm_sub₇ (norm_pow_le_one_of_norm_le_one₃ r1 _) y1 n).trans r)) ((norm_mul_le_right_of_norm_le_one (norm_pow_le_one_of_norm_le_one₃ y1 n)).trans (h n))) using 2
  rw [sub_add, ← sum_sub_distrib]
  exact congrArg _ (sum_congr rfl fun n _ => by ring)
theorem exists_teichmuller_norm_sub_lt_one {a : Qb p} (h : ‖a‖ ≤ 1) : ∃ t, PadicElementCondition t ∧ ‖a - t‖ < 1 := by
  rcases h.eq_or_lt with h | h
  · obtain ⟨N, ω, a, b, c⟩ := AbsoluteGenusZero.exists_teichmuller_rootOfUnity_near h
    exact ⟨ω, padicElementCondition_of_pow_eq_one a b, c⟩
  · exact ⟨0, ⟨1, one_ne_zero, by simp [hp.out.ne_zero]⟩, by simpa⟩
omit hp in
theorem pow_prime_pow_add_of_compatible_roots {M : Type} [Monoid M] {ζ : ℕ → M} (h : ∀ m, ζ (m + 1) ^ p = ζ m) (m j : ℕ) : ζ (m + j) ^ p ^ j = ζ m := by
  induction j with
  | zero => simp
  | succ j i => rw [pow_succ', pow_mul, ← add_assoc, h, i]
theorem inv_prime_lt_one₄ : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
theorem c5_y (k : κ < 1) (j : ℕ) : ∃ c : ℂ_[p], ‖c - 1‖ < 1 ∧ κ < ‖c ^ p ^ j - 1‖ := by
  obtain ⟨n, h⟩ := exists_pow_lt_of_lt_one (padicComplex_norm_prime_pos₂ (p := p)) k
  have n0 : n ≠ 0 := by rintro rfl; exact h.not_gt (by simpa using padicComplex_norm_prime_lt_one₆)
  obtain ⟨y, e⟩ := IsAlgClosed.exists_pow_nat_eq (p : ℂ_[p]) n0.bot_lt
  obtain ⟨c, f⟩ := IsAlgClosed.exists_pow_nat_eq (y + 1) (pow_pos hp.out.pos j)
  have y1 : ‖y‖ < 1 := (pow_lt_one_iff_of_nonneg (norm_nonneg _) n0).1 (by rw [← norm_pow, e]; exact padicComplex_norm_prime_lt_one₆)
  refine ⟨c, (pow_lt_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne (p ^ j))).1 ?_, lt_of_pow_lt_pow_left₀ n (norm_nonneg _) (by rwa [f, add_sub_cancel_right, ← norm_pow, e])⟩
  have := ultrametric_norm_sub_lt₄ y1 ((norm_pow_sub_sub_pow_sub_pow_le (c5_le1 (a := c) (NeZero.ne (p ^ j)) (by simpa [f] using y1.le) norm_one.le) norm_one.le j).trans_lt (by simpa using inv_prime_lt_one₄))
  rwa [f, one_pow, show ∀ a, y - (y + 1 - a - 1) = a by intro; ring, norm_pow] at this
end ProPGrothendieck.CurveTowers.C
