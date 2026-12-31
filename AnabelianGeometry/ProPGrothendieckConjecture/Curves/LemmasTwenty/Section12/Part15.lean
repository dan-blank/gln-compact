import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part14

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.L
open Filter Finset ProPGrothendieck.CurveTowers.C ProPGrothendieck.CurveTowers.R ProPGrothendieck.CurveTowers.O IsUltrametricDist
open ProPGrothendieck.CurveTowers.T.R (NegativePowerCoeff)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {κ ε B σ : ℝ}
theorem padicComplex_norm_sub_pow_le {a b : ℂ_[p]} {N : ℕ} (a1 : ‖a‖ ≤ 1) (b1 : ‖b‖ ≤ 1) (k : (p : ℝ)⁻¹ ≤ κ) (h : ‖a ^ p ^ N - b ^ p ^ N‖ ≤ κ) : ‖a - b‖ ^ p ^ N ≤ κ := by
  have := norm_sub_le_of_norm_le_of_norm_le h ((norm_pow_sub_sub_pow_sub_pow_le a1 b1 N).trans (by simpa using k))
  rwa [sub_right_comm _ ((a - b) ^ _), sub_sub_cancel, norm_pow] at this
theorem norm_sub_pow_prime_pow_le {a b : Qb p} {N : ℕ} (a1 : ‖a‖ ≤ 1) (b1 : ‖b‖ ≤ 1) (k : (p : ℝ)⁻¹ ≤ κ) (h : ‖a ^ p ^ N - b ^ p ^ N‖ ≤ κ) : ‖a - b‖ ^ p ^ N ≤ κ := by
  simp only [← PadicComplex.norm_extends, PadicComplex.coe_eq, map_sub, map_pow] at *
  exact padicComplex_norm_sub_pow_le a1 b1 k h
theorem norm_sub_one_pow_sub_le_inv {a : Qb p} (a1 : ‖a‖ ≤ 1) (N : ℕ) : ‖(a - 1) ^ p ^ N - (a ^ p ^ N - 1)‖ ≤ (p : ℝ)⁻¹ := by
  simp only [← PadicComplex.norm_extends, PadicComplex.coe_eq, map_sub, map_pow, map_one] at *
  rw [norm_sub_rev, sub_right_comm]
  simpa using norm_pow_sub_sub_pow_sub_pow_le a1 norm_one.le N
theorem norm_pow_sub_pow_le_of_norm_le_one₂ {a b : Qb p} (a1 : ‖a‖ ≤ 1) (b1 : ‖b‖ ≤ 1) (n : ℕ) : ‖a ^ n - b ^ n‖ ≤ ‖a - b‖ := by
  simp only [← PadicComplex.norm_extends, PadicComplex.coe_eq, map_sub, map_pow] at *
  exact norm_pow_sub_pow_le_norm_sub₇ a1 b1 n
theorem norm_coeff_lt_one_of_small_values {a : ℕ → ℂ_[p]} (k : κ < 1) (a1 : ∀ n, ‖a n‖ ≤ 1) (h : ∀ x, ‖x‖ < 1 → ∃ S, HasSum (fun n => a n * x ^ n) S ∧ ‖S‖ ≤ κ) (n : ℕ) : ‖a n‖ < 1 := by
  induction n using Nat.strong_induction_on with
  | _ n i =>
  obtain ⟨ι, ⟨i1, i2⟩, i3, i4⟩ := ((((eventually_all_finset (range n)).2 fun m o => nhdsWithin_le_nhds (eventually_ge_nhds (i m (mem_range.1 o)))).and (nhdsWithin_le_nhds (eventually_ge_nhds k))).and
    (Eventually.and (nhdsWithin_le_nhds (eventually_ge_nhds one_pos)) (self_mem_nhdsWithin (s := Set.Iio (1 : ℝ))))).exists
  obtain ⟨c, c1, c2⟩ := c5_y (p := p) i4 0
  obtain ⟨x, e⟩ := IsAlgClosed.exists_pow_nat_eq (c - 1) n.succ_pos
  rw [pow_zero, pow_one] at c2
  rw [← e, norm_pow] at c1 c2
  have x1 := (pow_lt_one_iff_of_nonneg (norm_nonneg x) n.succ_ne_zero).1 c1
  have x0 : 0 < ‖x‖ := norm_pos_iff.2 (by rintro rfl; simp at c2; exact c2.not_ge i3)
  obtain ⟨S, s1, s2⟩ := h x x1
  have t := norm_sub_le_of_norm_le_of_norm_le (norm_sub_le_of_norm_le_of_norm_le (s2.trans (i2.trans c2.le)) (norm_sub_sum_range_le_of_hasSum s1 (n + 1) fun m o => (norm_mul_le_right_of_norm_le_one (a1 m)).trans ((norm_pow _ _).trans_le (pow_le_pow_of_le_one x0.le x1.le o))))
    (norm_sum_le_of_forall_le_of_nonneg (s := range n) (f := fun m => a m * x ^ m) (by positivity) fun m o => by rw [mul_comm]; exact (norm_mul_le_right_of_norm_le_one (norm_pow_le_one_of_norm_le_one₃ x1.le m)).trans ((i1 m o).trans c2.le))
  rw [sub_sub_cancel, sum_range_succ, add_sub_cancel_left, norm_mul, norm_pow, pow_succ'] at t
  exact (le_of_mul_le_mul_right t (pow_pos x0 n)).trans_lt x1
theorem valuation_ge_inv_ramificationIndex {K : IntermediateField ℚ_[p] (Qb p)} {E : ℕ} {ϖ a : Qb p} (ba : Ba K E ϖ) (m : a ∈ K) (j : ‖a‖ < 1) : ValuationAtLeast₂ a (1 / E) := by
  refine (eq_or_ne a 0).elim (fun e => by rw [e, ValuationAtLeast₂, norm_zero]; positivity) fun e => ?_
  obtain ⟨n, o⟩ := ba.2.2.2.2.2 _ m e
  have p1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have E0 : (0 : ℝ) < E := by exact_mod_cast ba.2.1.bot_lt
  rw [o, ← Real.rpow_zero p, Real.rpow_lt_rpow_left_iff p1, neg_lt_zero, div_pos_iff_of_pos_right E0, Int.cast_pos] at j
  exact o.trans_le (Real.rpow_le_rpow_of_exponent_le p1.le (neg_le_neg (div_le_div_of_nonneg_right (by exact_mod_cast j) E0.le)))
theorem exists_add_pow_sub_pow_eq_mul {ω s : ℂ_[p]} (o : ‖ω‖ ≤ 1) (s1 : ‖s‖ ≤ 1) (n : ℕ) : ∃ U, (ω + s) ^ n - ω ^ n = s * U ∧ ‖U‖ ≤ 1 ∧ ‖ω * U - n * ω ^ n‖ ≤ ‖s‖ := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n i =>
    obtain ⟨U, a, b, c⟩ := i
    refine ⟨(ω + s) * U + ω ^ n, by linear_combination (ω + s) * a, ultrametric_norm_add_le₃ ((norm_mul_le_right_of_norm_le_one (ultrametric_norm_add_le₃ o s1)).trans b) (norm_pow_le_one_of_norm_le_one₃ o n), ?_⟩
    refine le_of_eq_of_le (congrArg norm ?_) ((norm_mul_le_right_of_norm_le_one o).trans (ultrametric_norm_add_le₃ c (norm_mul_le_right_of_norm_le_one (y := s) b)))
    push_cast
    ring
theorem norm_mul_sub_pow_le_lead_fixed_form {ω s x ρ t : ℂ_[p]} {n g q b A C : ℕ} (o : ‖ω‖ = 1) (on : ω ^ n = 1) (n1 : ‖(n : ℂ_[p])‖ = 1) (s1 : ‖s‖ < 1) (ρ1 : ‖ρ‖ ≤ 1) (t1 : ‖t‖ = 1) (e : q + C = b + A)
    (f1 : ‖x ^ p ^ C * (ω + s) ^ g - ((ω + s) ^ n - 1) ^ p ^ A‖ ≤ κ) (f2 : ‖ρ ^ p ^ b - s‖ ≤ κ) (f3 : ‖t ^ p ^ C * n ^ p ^ A - ω ^ p ^ A * ω ^ g‖ ≤ κ)
    (k0 : (p : ℝ)⁻¹ ≤ κ) (k1 : κ ≤ (B * ε) ^ p ^ C) (k2 : B ≤ ε ^ p ^ A) (B0 : 0 ≤ B) (ε0 : 0 ≤ ε) (ε1 : ε ≤ 1) :
    (‖ρ‖ ^ p ^ q ≤ B → ‖t * x - ρ ^ p ^ q‖ ≤ B * ε) ∧ (B < ‖ρ‖ ^ p ^ q → B < ‖x‖) := by
  obtain ⟨U, u1, u2, u3⟩ := exists_add_pow_sub_pow_eq_mul o.le s1.le n
  rw [on] at u1 u3
  rw [mul_one] at u3
  have S1 : ‖(ω + s) ^ g‖ = 1 := by rw [norm_pow, norm_add_eq_max_of_norm_ne_norm (o ▸ s1.ne'), o, max_eq_left s1.le, one_pow]
  have e' : (ρ ^ p ^ b) ^ p ^ A = (ρ ^ p ^ q) ^ p ^ C := by rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, e]
  have B1 := k2.trans (pow_le_one₀ ε0 ε1)
  have g1 := norm_sub_le_of_norm_le_of_norm_le f1 ((norm_mul_le_right_of_norm_le_one (norm_pow_le_one_of_norm_le_one₃ u2 (p ^ A))).trans ((norm_pow_sub_pow_le_norm_sub₇ (norm_pow_le_one_of_norm_le_one₃ ρ1 _) s1.le (p ^ A)).trans f2))
  rw [u1, e', mul_pow, show ∀ a b c d : ℂ_[p], a - b * c - c * (d - b) = a - c * d by intros; ring] at g1
  rw [← norm_pow]
  refine ⟨fun h => le_of_pow_le_pow_left₀ (NeZero.ne (p ^ C)) (by positivity) (padicComplex_norm_sub_pow_le ?_ (norm_pow_le_one_of_norm_le_one₃ ρ1 _) (k0.trans k1) ?_), fun h => not_le.1 fun l => h.not_ge ?_⟩
  · have := ultrametric_norm_add_le₃ (g1.trans (k1.trans (pow_le_one₀ (by positivity) (mul_le_one₀ B1 ε0 ε1)))) ((norm_mul_le_right_of_norm_le_one (norm_pow_le_one_of_norm_le_one₃ u2 (p ^ A))).trans (norm_pow_le_one_of_norm_le_one₃ (norm_pow_le_one_of_norm_le_one₃ ρ1 (p ^ q)) (p ^ C)))
    rw [sub_add_cancel, norm_mul, S1, mul_one, norm_pow, pow_le_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne _)] at this
    exact (norm_mul_le_right_of_norm_le_one t1.le).trans this
  · have k3 : κ ≤ ε ^ p ^ C := k1.trans (pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left ε0 B1) _)
    have s2 : ‖s‖ ≤ ε ^ p ^ C := by
      simpa using norm_sub_le_of_norm_le_of_norm_le (show ‖ρ ^ p ^ b‖ ≤ _ from le_of_pow_le_pow_left₀ (NeZero.ne (p ^ A)) (by positivity) (by
        rw [← norm_pow, e', norm_pow, pow_right_comm ε]; exact pow_le_pow_left₀ (norm_nonneg _) (h.trans k2) _)) (f2.trans k3)
    have g2 := norm_sub_le_of_norm_le_of_norm_le (ultrametric_norm_add_le₃ ((norm_mul_le_right_of_norm_le_one (norm_pow_le_one_of_norm_le_one₃ t1.le (p ^ C))).trans ((norm_pow_sub_pow_le_norm_sub₇ ((norm_mul_le_right_of_norm_le_one o.le).trans u2) n1.le (p ^ A)).trans (u3.trans s2))) (f3.trans k3))
      ((norm_mul_le_right_of_norm_le_one (norm_pow_le_one_of_norm_le_one₃ o.le (p ^ A))).trans ((norm_pow_sub_pow_le_norm_sub₇ (ultrametric_norm_add_le₃ o.le s1.le) o.le g).trans (by rwa [add_sub_cancel_left])))
    have g3 := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h (p ^ C)) g2 (norm_nonneg _) (by positivity)
    rw [← norm_pow, ← norm_mul, ← mul_pow B] at g3
    have := ultrametric_norm_add_le₃ ((norm_mul_le_right_of_norm_le_one (norm_pow_le_one_of_norm_le_one₃ t1.le (p ^ C))).trans ((norm_mul_le_right_of_norm_le_one (norm_pow_le_one_of_norm_le_one₃ o.le (p ^ A))).trans (g1.trans k1))) g3
    rw [← mul_one ‖_ - _‖, ← S1, ← norm_mul, ← mul_one ‖_ * _‖, ← one_pow (p ^ A), ← o, ← norm_pow, ← norm_mul]
    convert this using 2
    rw [mul_pow, mul_pow]
    ring
  · have U1 : ‖U‖ = 1 := by
      have := norm_add_eq_max_of_norm_ne_norm (n1 ▸ (u3.trans_lt s1).ne)
      rwa [sub_add_cancel, n1, max_eq_right (u3.trans s1.le), norm_mul, o, one_mul] at this
    have := norm_sub_le_of_norm_le_of_norm_le (show ‖x ^ p ^ C * (ω + s) ^ g‖ ≤ B ^ p ^ C by rw [norm_mul, S1, mul_one, norm_pow]; gcongr) (g1.trans (k1.trans (pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right B0 ε1) _)))
    rw [sub_sub_cancel, norm_mul, norm_pow, U1, one_pow, one_mul, norm_pow] at this
    exact le_of_pow_le_pow_left₀ (NeZero.ne _) B0 this
section
variable {a b : Qb p} (ε1 : ε < 1)
include ε1
theorem norm_mul_sub_one_le₂ (h : ‖a - 1‖ ≤ ε) (k : ‖b - 1‖ ≤ ε) : ‖a * b - 1‖ ≤ ε := by
  have := (norm_add_le_max (a * (b - 1)) (a - 1)).trans (max_le (by rwa [norm_mul, c2_eq (y := 1) (norm_one (α := Qb p) ▸ h.trans_lt ε1), norm_one, one_mul]) h)
  rwa [mul_sub_one, sub_add_sub_cancel] at this
theorem norm_pow_sub_one_le₄ (h : ‖a - 1‖ ≤ ε) (n : ℕ) : ‖a ^ n - 1‖ ≤ ε := by
  induction n with
  | zero => simpa using (norm_nonneg _).trans h
  | succ n i => rw [pow_succ]; exact norm_mul_sub_one_le₂ ε1 i h
omit ε1
theorem norm_div_sub_one_le (b0 : b ≠ 0) (h : ‖a - b‖ ≤ ε * ‖b‖) : ‖a / b - 1‖ ≤ ε := by rwa [div_sub_one b0, norm_div, div_le_iff₀ (norm_pos_iff.2 b0)]
end
variable {ζ : ℕ → Qb p} {b : ℕ} (hz : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) (σ0 : 0 < σ) (σ1 : σ < 1) (σb : σ ^ p ^ b = (p : ℝ)⁻¹)
include hz
theorem norm_rootOfUnity_eq_one_sub_one_le (m : ℕ) : ‖ζ m‖ = 1 ∧ ‖ζ m - 1‖ ≤ 1 := by
  have : ‖ζ m‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne (p ^ m))).1 (by rw [← norm_pow, (hz m).1.pow_eq_one, norm_one])
  exact ⟨this, by rw [sub_eq_add_neg]; exact (norm_add_le_max _ _).trans (by simp [this])⟩
include σ0 σb
theorem norm_rootOfUnity_sub_one_pow_eq {m : ℕ} (l : m < b) : ‖ζ (b - m) - 1‖ ^ (p - 1) = σ ^ p ^ (m + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt l
  have p1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have := sub_pos.2 p1
  refine (pow_left_inj₀ (by positivity) (by positivity) (NeZero.ne (p ^ k))).1 ?_
  rw [← pow_mul σ, ← pow_add, add_right_comm m 1, σb, add_assoc, Nat.add_sub_cancel_left, ← PadicComplex.norm_extends, PadicComplex.coe_eq, map_sub, map_one,
    SurfaceGroupOuterActions.C.norm_primitiveRoot_sub_one₂ ((hz (k + 1)).1.map_of_injective (algebraMap _ ℂ_[p]).injective), ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_neg_one,
    Nat.cast_mul, Nat.cast_pred hp.out.pos, Nat.cast_pow]
  congr 1
  field_simp
include σ1
end ProPGrothendieck.CurveTowers.T.L
