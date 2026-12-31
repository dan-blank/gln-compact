import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part02
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasEighteen.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Towers.CyclotomicNorms

noncomputable section
namespace ProPGrothendieck.CurveTowers.C
open Filter ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.R ProPGrothendieck.AbsoluteGenusZero Multiplicative Topology
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime]

theorem co_bd {E b d c i k M m : ℕ} (h1 : c < i) (h2 : i ≤ b) (h3 : p ^ c < d) (h4 : ¬ p ∣ M) (h5 : (p ^ c * M + 1) * 4 < 1 * E) (h6 : 4 * ((p ^ c + k) * m) < p ^ b) (h7 : 4 * m + 2 ≤ p ^ b)
    (h8 : p ^ c * M * (p ^ b - 1) * p ^ c < d * m) : Bd p E b d c i k M (m / E) (1 / E) := by
  refine ⟨h1, h2, h3, h4, fun N hN => ?_⟩
  have b4 : (1 : ℝ) ≤ p ^ c * M := by exact_mod_cast Nat.mul_pos (pow_pos hp.out.pos c) (Nat.pos_of_ne_zero fun h : M = 0 => h4 (h ▸ dvd_zero _))
  have b5 : (1 : ℝ) / p ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by exact_mod_cast hp.out.two_le)
  have E0 : (0 : ℝ) < E := by exact_mod_cast (by omega : 0 < E)
  have b8 : (p : ℝ) ^ c * M * (p ^ b - 1) * p ^ c < d * m := by
    rw [← Nat.cast_pow p b, ← Nat.cast_pred (by omega)]; exact_mod_cast h8
  have b1 : (4 * (((p : ℝ) ^ c + k) * m) : ℝ) < p ^ b := by exact_mod_cast h6
  have q4 : (4 * m + 2 : ℝ) ≤ p ^ b := by exact_mod_cast h7
  have b6 : ((p : ℝ) ^ c * M + 1) * 4 < 1 * E := by exact_mod_cast h5
  have m0 : (0 : ℝ) ≤ m := m.cast_nonneg
  clear h1 h2 h3 h4 h5 h6 h7 h8
  generalize (p : ℝ) ^ b = q at *
  have b2 : ((p : ℝ) ^ c + k) * m / q < 1 / 4 := by rw [div_lt_div_iff₀ (by linarith) four_pos]; linarith
  have b3 : (m : ℝ) / (q - 1) < 1 / 4 := by rw [div_lt_div_iff₀ (by linarith) four_pos]; linarith
  have b7 := mul_le_mul b4 (show 1 / 2 ≤ 1 - 1 / (p : ℝ) by linarith) (by norm_num) (by linarith)
  rw [hN, ← mul_div_assoc, div_right_comm, div_right_comm (m : ℝ), ← add_div, ← add_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, ← mul_div_assoc]
  simp only [div_lt_div_iff_of_pos_right E0]
  exact ⟨by rwa [div_lt_div_iff₀ E0 four_pos], by linarith, by linarith, b8⟩

theorem lt_sq_of_sub_one_le_mul {q d m : ℕ} (h : q - 1 ≤ d * m) (h' : m ^ 2 + 2 ≤ q) : q < d ^ 2 := by
  by_contra! c
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  have : r ^ 2 ≤ (d * m) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have : (d * m) ^ 2 ≤ (r + 1) * m ^ 2 := by rw [mul_pow]; exact Nat.mul_le_mul_right _ c
  have : m ^ 2 + 1 ≤ r := by omega
  nlinarith

theorem co_re {m E q n : ℝ} (a : 2 * m < E) (b : 4 * m + 2 ≤ q) (c : n * m ≤ E) (d : 0 < m) : m / E * q / (q - 1) < 1 ∧ n * (m / E / q) ≤ 1 := by
  have E0 : 0 < E := by linarith
  constructor
  · rw [div_lt_one (by linarith), div_mul_eq_mul_div, div_lt_iff₀ E0]; nlinarith
  · rw [← mul_div_assoc, ← mul_div_assoc, div_le_one (by linarith), div_le_iff₀ E0]; nlinarith

theorem co_m {ζ : Qb p} {j e : ℕ} (j0 : j ≠ 0) (h : IsPrimitiveRoot ζ (p ^ j)) {m : ℤ} (e0 : e ≠ 0) (a : HasValuationEq (ζ - 1) (m / e)) : ∃ m₀ : ℕ, m₀ * (p ^ (j - 1) * (p - 1)) = e ∧ HasValuationEq (ζ - 1) (m₀ / e) := by
  have := SenTheoryCharts.norm_primitiveRoot_sub_one_pow₂ (by omega) h
  rw [a, prime_rpow_neg_pow, ← Real.rpow_neg_one] at this
  have := le_antisymm (prime_rpow_neg_le_rpow_neg_iff.1 this.le) (prime_rpow_neg_le_rpow_neg_iff.1 this.ge)
  rw [← mul_div_assoc, eq_div_iff (by exact_mod_cast e0), one_mul] at this
  have b : (e : ℤ) = (p ^ (j - 1) * (p - 1) : ℕ) * m := by exact_mod_cast this
  obtain ⟨m₀, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ m by by_contra! c; nlinarith [Nat.pos_of_ne_zero e0, Int.natCast_nonneg (p ^ (j - 1) * (p - 1))])
  exact ⟨m₀, by rw [mul_comm]; exact_mod_cast b.symm, by simpa using a⟩

def characterValueIs {K : IntermediateField ℚ_[p] (Qb p)} (h : Qb p ≃ₐ[K] Qb p) (A n : Qb p) : Prop := ∀ Y, Y ^ p - Y = A → ‖h Y - Y - n‖ < 1

theorem exists_artinSchreier_root₅ (A : Qb p) : ∃ U : Qb p, U ^ p - U = A := by
  obtain ⟨U, hU⟩ := IsAlgClosed.exists_root (Polynomial.X ^ p - (Polynomial.X + Polynomial.C A)) (by
    rw [Polynomial.degree_sub_eq_left_of_degree_lt (by rw [Polynomial.degree_X_add_C, Polynomial.degree_X_pow]; exact_mod_cast hp.out.one_lt), Polynomial.degree_X_pow]
    exact_mod_cast hp.out.ne_zero)
  exact ⟨U, by simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hU; linear_combination hU⟩

theorem co_sub {K : IntermediateField ℚ_[p] (Qb p)} (hK : ∀ a, PadicElementCondition a → a ∈ K) {h : Qb p ≃ₐ[K] Qb p} {e A A' n n' : Qb p} (e1 : ‖e‖ ≤ 1) (e2 : ‖(p : Qb p)‖ ≤ ‖e‖)
    (a : ‖e * A‖ ≤ 1 ∧ characterValueIs h A n) (a' : ‖e * A'‖ ≤ 1 ∧ characterValueIs h A' n') : ‖e * (A - A')‖ ≤ 1 ∧ characterValueIs h (A - A') (n - n') := by
  obtain ⟨c, rfl⟩ := IsAlgClosed.exists_pow_nat_eq e hp.out.pos
  have c1 : ‖c‖ ≤ 1 := (pow_le_one_iff_of_nonneg (norm_nonneg _) hp.out.ne_zero).1 (by rwa [← norm_pow])
  have b : ‖c ^ p * (A - A')‖ ≤ 1 := by rw [mul_sub]; exact r2_sub a.1 a'.1
  refine ⟨b, fun Y hY => ?_⟩
  obtain ⟨U, hU⟩ := exists_artinSchreier_root₅ A
  obtain ⟨V, hV⟩ := exists_artinSchreier_root₅ A'
  have y := c2_le c1 (hY ▸ b)
  have u := c2_le c1 (hU ▸ a.1)
  have v := c2_le c1 (hV ▸ a'.1)
  have k : ‖Y + V - U‖ ≤ 1 := by
    have := r2_sub (c2_fr e2 y v) (c2_fr e2 (x := Y + V - U) (by rw [mul_sub, mul_add]; exact r2_sub (r2_add y v) u) u)
    rw [← one_mul (Y + V - U)]
    refine c2_le (c := 1) (by simp) (this.trans_eq' (congrArg _ ?_))
    rw [sub_add_cancel]; linear_combination hU - hY - hV
  exact (norm_sub_lt_of_lt_of_lt₂ (norm_add_lt_of_lt_of_lt (c2_res hK h k) (a.2 U hU)) (a'.2 V hV)).trans_eq' (congrArg _ (by rw [map_sub, map_add]; ring))

theorem not_dvd_of_characterValueIs {K : IntermediateField ℚ_[p] (Qb p)} {h : Qb p ≃ₐ[K] Qb p} {A Y : Qb p} {n : ℤ} (a : characterValueIs h A n) (hY : Y ^ p - Y = A) (e : ‖h Y - Y‖ = 1) : ¬ (p : ℤ) ∣ n := by
  rintro ⟨k, rfl⟩
  have := norm_add_lt_of_lt_of_lt (a Y hY) (b := ((p * k : ℤ) : Qb p)) (by push_cast; exact (r2_mul le_rfl (IsUltrametricDist.norm_intCast_le_one _ k)).trans_lt padicAlgCl_norm_prime_lt_one₂)
  rw [sub_add_cancel, e] at this
  exact this.false

variable {Y : ClosedProPSurfaceGroup p} {τ : Y.Q →* Multiplicative ℤ_[p]} {U : Subgroup Y.Q} {E : Y.Q → ℤ_[p]}

theorem eventually_pow_dvd_nhds_zero (k : ℕ) : ∀ᶠ z in 𝓝 (0 : ℤ_[p]), (p : ℤ_[p]) ^ k ∣ z := by
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℤ_[p]) (zpow_pos (show (0 : ℝ) < p by exact_mod_cast hp.out.pos) (-k : ℤ))] with z hz
  exact Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow z k).1 (by simpa using hz))

end ProPGrothendieck.CurveTowers.C
