import GaussianModel.MaassForms.Line.Frames.GaussNorm
import GaussianModel.MaassForms.Line.Frames.LaurentSeries

noncomputable section
namespace Maass.Line
open Adic Polynomial Finset IsUltrametricDist Filter Matrix
variable {ℓ : ℕ} [Fact ℓ.Prime] {E : Type} [NormedField E] [IsUltrametricDist E] [CharZero E] (F : Quadratic ℓ E)
  {a b : Fin 2 → ℚ} {t : ℝ} {n m m₀ : (Fin 2 → ℚ) →₀ ℕ} {e d s : ℕ} {h : E[X]}

variable (ℓ) in
def Separated (e : ℕ) (n : (Fin 2 → ℚ) →₀ ℕ) : Prop := ∀ b, n b ≠ 0 → ∀ a, n a ≠ 0 → a - b ∈ disc ℓ (-e) → a = b

theorem Separated.mono (h : Separated ℓ e m) (l : n ≤ m) : Separated ℓ e n :=
  fun b x a y => h b (by have := l b; omega) a (by have := l a; omega)

theorem exists_compact_orders (D : Div ℓ) : ∃ K, IsCompact K ∧ ∀ g : Shift ℓ, ∃ u, ∀ {r N a}, orders r N (g • D) a ≠ 0 → u + addr ℓ a ∈ K :=
  ⟨_, hasCompactSupport_div D, fun g => ⟨shift.symm g⁻¹, fun h => subset_tsupport _ (of_orders_ne_zero h).2.ne'⟩⟩

theorem exists_separated_orders (D : Div ℓ) : ∃ e, ∀ r N (g : Shift ℓ), Separated ℓ e (orders r N (g • D)) := by
  obtain ⟨K, c, h⟩ := exists_compact_orders D
  obtain ⟨e, s⟩ := ((tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).eventually (eventually_separated c)).exists
  exact ⟨e, fun r N g b x a y => (h g).elim fun u h => s u a b (h y) (h x)⟩

theorem exists_zerosIn_le (D : Div ℓ) (j) : ∃ C : ℕ, ∀ r N (g : Shift ℓ) b, zerosIn ℓ b j (orders r N (g • D)) ≤ C * N := by
  obtain ⟨K, c, h⟩ := exists_compact_orders D
  obtain ⟨A, x⟩ := exists_card_sites_le c
  obtain ⟨B, y⟩ := exists_orders_le D
  refine ⟨A * ℓ ^ (2 * j.toNat) * B, fun r N g b => (h g).elim fun u h => ?_⟩
  rw [zerosIn, Finsupp.degree_apply, mul_assoc]
  refine (sum_le_card_nsmul _ _ _ fun a _ => ?_).trans (Nat.mul_le_mul_right _ (x j u b _ fun a m => ?_))
  · rw [Finsupp.filter_apply]; split <;> simp [y]
  · simp only [Finsupp.support_filter, mem_filter, Finsupp.mem_support_iff] at m; exact ⟨m.2, h m.1⟩

theorem prime_pow_eq_exp (C N : ℕ) : (ℓ : ℝ) ^ (C * N) = Real.exp (C * Real.log ℓ * N) := by
  rw [mul_right_comm, ← Nat.cast_mul, Real.exp_nat_mul, Real.exp_log prime_pos]

namespace Quadratic

def Small (n m : (Fin 2 → ℚ) →₀ ℕ) (t : ℝ) (h : E[X]) : Prop := ∀ b, ∀ s < m b, ‖(taylor (F.pos b) h).coeff s‖ ≤ t * F.gauss b 0 (F.zeros n)

variable {F} in
theorem Small.mono (s : F.Small n m t h) (l : m₀ ≤ m) : F.Small n m₀ t h := fun b _ q => s b _ (q.trans_le (l b))

theorem gauss_erase : F.gauss b 0 (F.zeros (n.erase b)) = F.gauss b 0 (F.zeros n) := by rw [← F.zeros_erase_mul n b]; simp

section
variable {I : Type} [Fintype I] {c : I ↪ (Fin 2 → ℚ) × ℕ} (hc : ∀ {a j}, (a, j) ∈ Set.range c ↔ j < n a) {x : I → E}
include hc

theorem coeff_expand_le (sep : ∀ a, n a ≠ 0 → a - b ∈ disc ℓ (-e) → a = b) (l : zerosIn ℓ b 0 n + s ≤ d)
    (h : ∀ v ≤ s, ‖(taylor (F.pos b) (F.numer n c x)).coeff v‖ ≤ t * F.gauss b 0 (F.zeros n)) : ‖(F.expand n c b x).coeff s‖ ≤ ℓ ^ (e * d) * t := by
  have t0 : 0 ≤ t := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h s le_rfl)) (by simp)
  have q : F.gauss b (-e) (F.zeros (n.erase b)) = ‖(F.zeros (n.erase b)).eval (F.pos b)‖ :=
    F.gauss_zeros_eq_eval fun a z m => by rw [Finsupp.erase_apply] at z; grind
  have := norm_coeff_div_le (f := F.expand n c b x) (u := (taylor (F.pos b) (F.zeros (n.erase b)) : E[X])) (s := s) (t := t * (ℓ ^ e) ^ zerosIn ℓ b 0 n)
    (radius_pos (ℓ := ℓ) (-e)) (by simpa using F.eval_zeros_ne_zero (n := n.erase b) (by simp))
    (fun s => by rw [coeff_coe, coeff_coe, taylor_coeff_zero, ← q]; apply le_gauss) fun v l => by
      grw [F.expand_mul hc, coeff_coe, coeff_coe, taylor_coeff_zero, ← q, pow_le_one₀ (radius_pos _).le (zpow_le_one_of_nonpos₀ one_lt_prime.le (by simp)),
        mul_one, h v l, ← gauss_erase, F.gauss_zeros_le e (neg_add_cancel _), mul_assoc,
        pow_le_pow_right₀ (one_le_pow₀ one_lt_prime.le) (zerosIn_mono le_rfl (le_self_add.trans_eq (n.erase_add_single b)))]
  rw [_root_.zpow_neg, zpow_natCast, inv_pow, mul_inv_le_iff₀ (pow_pos (pow_pos prime_pos _) _)] at this
  grw [this, pow_mul, ← pow_le_pow_right₀ (one_le_pow₀ one_lt_prime.le) l]; apply le_of_eq; ring

theorem norm_le_of_small (sep : Separated ℓ e n) (l : ∀ b, zerosIn ℓ b 0 n ≤ d) (p : 0 ≤ t) (h : F.Small n n t (F.numer n c x)) : ‖x‖ ≤ ℓ ^ (e * (2 * d)) * t :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun u => by
    have : (c u).2 < n (c u).1 := hc.1 ⟨u, rfl⟩
    have := l (c u).1; have := le_zerosIn.trans this
    rw [← F.coeff_expand hc x u]
    exact F.coeff_expand_le hc (sep _ (by omega)) (by omega) fun v _ => h _ v (by omega)
end

def Determines (r : ℤ) (n z : (Fin 2 → ℚ) →₀ ℕ) (C : ℝ) : Prop := z.degree = n.degree ∧ ∀ h : E[X], h.degree < (n.degree : ℕ) →
  ∀ t ≥ 0, F.Small n z t h → ∀ b ∈ disc ℓ r, F.gauss b 0 h ≤ C * t * F.gauss b 0 (F.zeros n)

end Quadratic

namespace Poles
variable {σ : Scale} {r : σ → ℤ} {w : ℝ} {ι : σ → Type} (P : Poles ℓ r w ι)

theorem exists_le_orders (A : Div ℓ) : ∃ D ≥ A, ∀ᶠ i in σ.𝒰, P.order i ≤ orders (r i) (σ.N i) D := by
  obtain ⟨K, C, c, h⟩ := P.bounded
  obtain ⟨D, e⟩ : ∃ D : Div ℓ, ∀ u ∈ K, D u = 1 := (exists_profile (G := Shift ℓ) c isOpen_univ (Set.subset_univ _)).imp fun _ h => h.1
  refine ⟨A ⊔ C • D, le_sup_left, h.mono fun i h => le_trans (fun a => ?_) (orders_mono le_rfl le_sup_right)⟩
  by_cases z : P.order i a = 0
  · simp [z]
  obtain ⟨x, y, l⟩ := h a z
  rwa [orders_of_mem x, Divisor.nsmul_apply, e _ y, mul_one, ← Nat.cast_mul, Nat.floor_natCast]

variable [∀ i, Fintype (ι i)]

theorem norm_le : ∃ C : ℝ, ∀ᶠ i in σ.𝒰, ∀ x, ∀ t ≥ 0, (∀ b ∈ disc ℓ (r i), F.gauss b 0 (P.numerator F i x) ≤ t * F.gauss b 0 (F.zeros (P.order i))) →
    ‖x‖ ≤ Real.exp (C * σ.N i) * t := by
  obtain ⟨D, -, l⟩ := P.exists_le_orders 0
  obtain ⟨e, sep⟩ := exists_separated_orders D
  obtain ⟨C, c⟩ := exists_zerosIn_le D 0
  refine ⟨(e * (2 * C) : ℕ) * Real.log ℓ, l.mono fun i l x t p h => ?_⟩
  rw [← one_smul (Shift ℓ) D] at l
  rw [← prime_pow_eq_exp, mul_assoc e, mul_assoc 2]
  exact F.norm_le_of_small P.mem_range ((sep _ _ _).mono l) (fun b => (zerosIn_mono le_rfl l).trans (c ..)) p fun b s q =>
    (F.coeff_le_gauss ..).trans (h b (of_orders_ne_zero (Nat.ne_zero_of_lt (q.trans_le (l b)))).1)

end Poles
end Maass.Line
