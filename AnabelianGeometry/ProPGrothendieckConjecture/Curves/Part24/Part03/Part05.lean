import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Lemmas.Part04
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Part03.Part07
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Section12.Lemmas
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part13

noncomputable section
namespace ProPGrothendieck.CurveTowers.X.L
open ProPGrothendieck.CurveTowers.V.L hiding HasLinearLead TwoTowerAuxiliaryStatement C2 HyperellipticCircleData Q0 Q1 D1 ForAllTwoTowerFamilies HyperellipticLevelParameterLemma D5 D8 HyperellipticCoreLemma
open ProPGrothendieck.CurveTowers.T.L hiding IsCircleCoordinate ForAllCyclicTowersWithFamily GenusOneLevelParameterLemma D5 D8 GenusOneCoreLemma C2
open Filter IntermediateField ProPGrothendieck.CurveTowers.R Multiplicative
open ProPGrothendieck.CurveTowers.C (c5_ad val_sub_le_of_le val_add_lt_of_lt pow_prime_pow_add_of_compatible_roots inv_prime_lt_one₄ c5_le1 c5_pol ultrametric_norm_add_le₃ norm_sub_le_of_norm_le_of_norm_le norm_mul_le_right_of_norm_le_one norm_pow_le_one_of_norm_le_one₃ norm_pow_sub_pow_le_norm_sub₇ norm_sub_sum_range_le_of_hasSum norm_add_pow_sub_pow_sub_pow_le exists_teichmuller_norm_sub_lt_one)
open IsUltrametricDist
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [hp : Fact p.Prime] {κ σ : ℝ} {𝓃 : ℕ}
theorem norm_coeff_sub_mul_taylor_lt_one {c : ℕ → Qb p} {ω a : Qb p} {j : ℕ} (c1 : ∀ n, ‖c n‖ ≤ 1) (o : ‖ω‖ = 1) (a1 : ‖a‖ = 1) (k : κ < 1) (k0 : (p : ℝ)⁻¹ ≤ κ) (h : ∀ x : ℂ_[p], ‖x‖ < 1 → ∃ ψ s : ℂ_[p],
    HasSum (fun n => c n * x ^ n) ψ ∧ ‖ψ‖ ≤ 1 ∧ ‖s‖ ≤ 1 ∧ ‖x ^ p ^ j - s‖ ≤ κ ∧ ‖ψ ^ p ^ j - a ^ p ^ j * (ω ^ p ^ j + s) ^ 𝓃‖ ≤ κ) (n : ℕ) : ‖c n - a * PowerCoeff ω 𝓃 n‖ < 1 := by
  have κ0 : 0 ≤ κ := le_trans (by positivity) k0
  have q0 : p ^ j ≠ 0 := NeZero.ne _
  rw [← PadicComplex.norm_extends]
  refine norm_coeff_lt_one_of_small_values (a := fun n => ((c n - a * PowerCoeff ω 𝓃 n : Qb p) : ℂ_[p])) (Real.rpow_lt_one κ0 k (inv_pos.2 (Nat.cast_pos.2 q0.bot_lt))) (fun n => by
    rw [PadicComplex.norm_extends]; exact r2_sub (c1 n) (r2_mul a1.le (norm_powerCoeff_le_one o 𝓃 n))) (fun x x1 => ?_) n
  obtain ⟨ψ, s, s1, s2, s3, s4, s5⟩ := h x x1
  refine ⟨_, by simpa only [PadicComplex.coe_eq, map_sub, map_mul, sub_mul, mul_assoc] using s1.sub ((hasSum_powerCoeff_mul_pow ω 𝓃 x).mul_left (a : ℂ_[p])), le_of_pow_le_pow_left₀ q0 (by positivity) ?_⟩
  rw [← PadicComplex.norm_extends, PadicComplex.coe_eq] at o a1
  simp only [PadicComplex.coe_eq] at s5
  rw [Real.rpow_inv_natCast_pow κ0 q0]
  refine padicComplex_norm_sub_pow_le s2 ((norm_mul_le_right_of_norm_le_one a1.le).trans (norm_pow_le_one_of_norm_le_one₃ (ultrametric_norm_add_le₃ o.le x1.le) _)) k0 (le_of_eq_of_le (congrArg norm ?_) (norm_sub_le_of_norm_le_of_norm_le s5 ((norm_mul_le_right_of_norm_le_one (norm_pow_le_one_of_norm_le_one₃ a1.le (p ^ j))).trans ((norm_pow_sub_pow_le_norm_sub₇ (norm_pow_le_one_of_norm_le_one₃ (ultrametric_norm_add_le₃ o.le x1.le) (p ^ j)) (ultrametric_norm_add_le₃ (norm_pow_le_one_of_norm_le_one₃ o.le (p ^ j)) s3) 𝓃).trans (le_of_eq_of_le (by congr 1; ring) (ultrametric_norm_add_le₃ ((norm_add_pow_sub_pow_sub_pow_le o.le x1.le j).trans (by simpa using k0)) s4))))))
  rw [mul_pow, pow_right_comm _ 𝓃]; ring
theorem norm_sub_mul_taylor_lt_one_of_prime_pow {c c' ω a : Qb p} {N n : ℕ} (o : ‖ω‖ = 1) (a1 : ‖a‖ = 1) (c1 : ‖c'‖ ≤ 1) (h : ‖c' ^ p ^ N - c‖ < 1) (k : ‖c - a ^ p ^ N * PowerCoeff (ω ^ p ^ N) 𝓃 n‖ < 1) : ‖c' - a * PowerCoeff ω 𝓃 n‖ < 1 := by
  have e : ‖PowerCoeff ω 𝓃 n ^ p ^ N - PowerCoeff (ω ^ p ^ N) 𝓃 n‖ < 1 := by
    rw [powerCoeff_eq_choose_mul_pow, powerCoeff_eq_choose_mul_pow, mul_pow, pow_right_comm, ← sub_mul, norm_mul, norm_pow, norm_pow, o, one_pow, one_pow, mul_one]
    exact (fermat_norm_intCast_pow_prime_pow_sub_le _ _).trans_lt inv_prime_lt_one₄
  exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne _)).1 ((norm_sub_pow_prime_pow_le (N := N) c1 (r2_mul a1.le (norm_powerCoeff_le_one o 𝓃 n)) (le_max_left _ _) (le_max_right _ _)).trans_lt (max_lt inv_prime_lt_one₄ ((norm_sub_lt_of_lt_of_lt₂ (norm_add_lt_of_lt_of_lt h k) ((r2_mul le_rfl (b := a ^ p ^ N) (by simp [a1])).trans_lt e)).trans_eq' (congrArg _ (by rw [mul_pow]; ring)))))
theorem norm_div_cyclotomic_prod_sub_one_le_pow {ζ : ℕ → Qb p} {b : ℕ} (hz : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) (σ0 : 0 < σ) (σ1 : σ < 1) (σb : σ ^ p ^ b = (p : ℝ)⁻¹) (p2 : p ≠ 2) {β ϱ ϱ₁ : Qb p} {j m i J D k : ℕ} (lj : j ≤ b) (lm : m < b) (li : i < b) (l : k + p ≤ p ^ j) (l' : k * 2 ≤ p ^ j) (r1 : ‖ϱ‖ ≤ 1) (r2 : σ ≤ ‖ϱ‖) (k0 : k ≠ 0)
    (hβ : ‖β ^ p ^ (b - j) - (ζ j - 1)‖ ≤ (p : ℝ)⁻¹) (hϱ : ‖ϱ₁ ^ p ^ (b - j) - ϱ ^ p ^ (b - j)‖ ≤ (p : ℝ)⁻¹) :
    ‖β ^ (J * p ^ m + D * p ^ i) * ϱ₁ ^ 𝓃 / ((ζ (b - m) - 1) ^ J * (ζ (b - i) - 1) ^ D * ϱ ^ 𝓃) - 1‖ ≤ σ ^ k := by
  have ε1 := pow_lt_one₀ σ0.le σ1 k0
  have mo {a c : ℕ} (h : a ≤ c) : σ ^ c ≤ σ ^ a := pow_le_pow_of_le_one σ0.le σ1.le h
  have p3 : 2 ≤ p - 1 := by have := hp.out.two_le; omega
  have lo {m : ℕ} (l : m < b) : σ ^ p ^ (m + 1) ≤ ‖ζ (b - m) - 1‖ ^ 2 := norm_rootOfUnity_sub_one_pow_eq hz σ0 σb l ▸ pow_le_pow_of_le_one (norm_nonneg _) (norm_rootOfUnity_eq_one_sub_one_le hz _).2 p3
  have ne {m : ℕ} (l : m < b) : ζ (b - m) - 1 ≠ 0 := fun e => (lo l).not_gt (by rw [e]; simpa using pow_pos σ0 _)
  have fq {m : ℕ} (l : m ≤ b) : ‖(ζ b - 1) ^ p ^ m - (ζ (b - m) - 1)‖ ≤ (p : ℝ)⁻¹ := by
    have := pow_prime_pow_add_of_compatible_roots (fun n => (hz n).2) (b - m) m
    rw [Nat.sub_add_cancel l] at this
    exact this ▸ norm_sub_one_pow_sub_le_inv (norm_rootOfUnity_eq_one_sub_one_le hz b).1.le m
  have a1 {m : ℕ} (l : m < b) : ‖(ζ b - 1) ^ p ^ m / (ζ (b - m) - 1) - 1‖ ≤ σ ^ k := norm_div_sub_one_le (ne l) ((fq l.le).trans (le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (by
    rw [← σb, mul_pow, sq, ← pow_mul]
    exact mul_le_mul (mo (l'.trans (Nat.pow_le_pow_right hp.out.pos lj))) ((mo (Nat.pow_le_pow_right hp.out.pos l)).trans (lo l)) (by positivity) (by positivity))))
  have a2 {x y : Qb p} (y1 : ‖y‖ ≤ 1) (y2 : σ ^ p ≤ ‖y‖) (h : ‖x ^ p ^ (b - j) - y ^ p ^ (b - j)‖ ≤ (p : ℝ)⁻¹) : ‖x / y - 1‖ ≤ σ ^ k := by
    have := norm_sub_pow_prime_pow_le (c5_le1 (NeZero.ne _) (h.trans inv_prime_lt_one₄.le) ((norm_pow _ _).trans_le (pow_le_one₀ (norm_nonneg _) y1))) y1 le_rfl h
    rw [← σb, ← Nat.add_sub_cancel' lj, pow_add, pow_mul, Nat.add_sub_cancel_left] at this
    refine norm_div_sub_one_le (norm_pos_iff.1 ((pow_pos σ0 _).trans_le y2)) ((le_of_pow_le_pow_left₀ (NeZero.ne _) (by positivity) this).trans ((mo l).trans ?_))
    rw [pow_add]
    gcongr
  have b0 := lo (Nat.zero_lt_of_lt lm)
  have b1 := ne (Nat.zero_lt_of_lt lm)
  rw [Nat.sub_zero] at b0 b1
  have a3 := a2 (x := β) (norm_rootOfUnity_eq_one_sub_one_le hz b).2 (le_trans (by simp) (b0.trans (pow_le_of_le_one (norm_nonneg _) (norm_rootOfUnity_eq_one_sub_one_le hz b).2 two_ne_zero))) (by
    have := fq (Nat.sub_le b j)
    rw [Nat.sub_sub_self lj, norm_sub_rev] at this
    simpa using (norm_add_le_max _ _).trans (max_le hβ this))
  have a4 := a2 r1 ((pow_le_of_le_one σ0.le σ1.le hp.out.ne_zero).trans r2) hϱ
  convert norm_mul_sub_one_le₂ ε1 (norm_mul_sub_one_le₂ ε1 (norm_pow_sub_one_le₄ ε1 a3 (J * p ^ m + D * p ^ i)) (norm_mul_sub_one_le₂ ε1 (norm_pow_sub_one_le₄ ε1 (a1 lm) J) (norm_pow_sub_one_le₄ ε1 (a1 li) D))) (norm_pow_sub_one_le₄ ε1 a4 𝓃) using 3
  rw [div_pow, div_pow, div_pow, div_mul_div_comm (_ ^ J), ← pow_mul', ← pow_mul', ← pow_add, div_mul_div_cancel₀ (pow_ne_zero _ b1), div_pow, div_mul_div_comm]
end
end ProPGrothendieck.CurveTowers.X.L
