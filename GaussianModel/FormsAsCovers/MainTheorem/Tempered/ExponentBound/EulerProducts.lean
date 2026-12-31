import Mathlib

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Quarter

open NumberField Module Complex Filter Topology Finset
open scoped Classical ComplexOrder

local notation "Place" E:max => IsDedekindDomain.HeightOneSpectrum (𝓞 E)

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] {σ : ℝ} {s : ℂ} {a : Place E → ℂ}

abbrev PlaceNorm₄ (v : Place E) : ℕ := v.asIdeal.absNorm

theorem one_lt (v : Place E) : 1 < PlaceNorm₄ v := NumberField.HeightOneSpectrum.one_lt_absNorm v

theorem exists_below (v : Place E) : ∃ p k : ℕ, p.Prime ∧ (p : 𝓞 E) ∈ v.asIdeal ∧ PlaceNorm₄ v = p ^ (k + 1) := by
  obtain ⟨p, k, pos, m, pr, e⟩ := Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
  exact ⟨p, k - 1, pr, m, by rwa [Nat.sub_add_cancel pos]⟩

theorem card_le {T : Finset (Place E)} {p : ℕ} (h : ∀ v ∈ T, (PlaceNorm₄ v).minFac = p) : #T ≤ finrank ℚ E := by
  have key v (m : v ∈ T) : 1 < p ∧ p ≤ PlaceNorm₄ v ∧ (p : 𝓞 E) ∈ v.asIdeal := by
    obtain ⟨q, k, pr, on, e⟩ := exists_below v
    rw [← h v m, e, pr.pow_minFac (by simp)]; exact ⟨pr.one_lt, Nat.le_self_pow (by simp) _, on⟩
  obtain rfl | ⟨v, m⟩ := T.eq_empty_or_nonempty
  · simp
  have one := (key v m).1
  have : ∏ v ∈ T, v.asIdeal ∣ .span {(p : 𝓞 E)} := prod_dvd_of_coprime (fun a _ b _ => a.isCoprime_of_ne b) fun v m => Ideal.dvd_span_singleton.2 (key v m).2.2
  replace this := map_dvd Ideal.absNorm this
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, map_prod] at this
  exact (Nat.pow_le_pow_iff_right one).1 ((pow_card_le_prod _ _ _ fun v m => (key v m).2.1).trans (Nat.le_of_dvd (by positivity) this))

theorem sum_below (h : 1 < σ) (S : Finset (Place E)) : ∑ v ∈ S, (((PlaceNorm₄ v).minFac : ℝ) ^ σ)⁻¹ ≤ finrank ℚ E * ∑' n : ℕ, ((n : ℝ) ^ σ)⁻¹ := by
  grw [sum_comp (fun n : ℕ => ((n : ℝ) ^ σ)⁻¹) fun v => (PlaceNorm₄ v).minFac,
    ← (Real.summable_nat_rpow_inv.2 h).sum_le_tsum (S.image fun v => (PlaceNorm₄ v).minFac) fun _ _ => by positivity, mul_sum]
  exact sum_le_sum fun p _ => by grw [nsmul_eq_mul, card_le (p := p) (by simp)]

theorem norm_term (x : ℂ) (v : Place E) : ‖x / (PlaceNorm₄ v : ℂ) ^ s‖ = ‖x‖ * ((PlaceNorm₄ v : ℝ) ^ s.re)⁻¹ := by rw [norm_div, norm_natCast_cpow_of_pos (one_lt v).le]; rfl

theorem term_le (x : ℂ) (v : Place E) (h : σ ≤ s.re) : ‖x / (PlaceNorm₄ v : ℂ) ^ s‖ ≤ ‖x‖ * ((PlaceNorm₄ v : ℝ) ^ σ)⁻¹ := by
  have : (1 : ℝ) ≤ PlaceNorm₄ v := mod_cast (one_lt v).le
  rw [norm_term]; gcongr

@[fun_prop] theorem differentiable_term (x : ℂ) (v : Place E) : Differentiable ℂ fun s : ℂ => x / (PlaceNorm₄ v : ℂ) ^ s :=
  have ne : (PlaceNorm₄ v : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (one_lt v).ne_bot
  (differentiable_const x).div (differentiable_id.const_cpow (.inl ne)) fun _ => cpow_ne_zero_iff.2 (.inl ne)

def Hol (H : ℂ → ℂ) : Prop := ∀ s : ℂ, 1 / 2 < s.re → DifferentiableAt ℂ H s

theorem hol_of {H : ℂ → ℂ} (h : ∀ σ > 1 / 2, DifferentiableOn ℂ H {s | σ < s.re}) : Hol H := fun _ l =>
  let ⟨σ, a, b⟩ := exists_between l; (h σ a).differentiableAt ((isOpen_lt continuous_const continuous_re).mem_nhds b)

theorem exists_thin {A} (bound : ∀ v, ‖a v‖ ≤ A) (zero : ∀ᶠ v in cofinite, (PlaceNorm₄ v).Prime → a v = 0) :
    ∃ H, Hol H ∧ ∀ s : ℂ, 1 < s.re → HasSum (fun v => a v / (PlaceNorm₄ v : ℂ) ^ s) (H s) := by
  have sum {σ : ℝ} (h : 1 / 2 < σ) : Summable fun v => ‖a v‖ * ((PlaceNorm₄ v : ℝ) ^ σ)⁻¹ :=
    ((summable_of_sum_le (fun _ => by positivity) (sum_below (σ := 2 * σ) (by linarith))).mul_left A).of_norm_bounded_eventually <| zero.mono fun v z => by
      have := (norm_nonneg _).trans (bound v)
      obtain ⟨p, _ | k, pr, -, e⟩ := exists_below v
      · rw [z (by simpa [e]), norm_zero, zero_mul, norm_zero]; positivity
      have := pr.pos
      grw [Real.norm_of_nonneg (by positivity), bound, e, pr.pow_minFac (by simp), Real.rpow_mul (by simp), Real.rpow_two, ← Nat.cast_pow]; gcongr <;> omega
  exact ⟨_, hol_of fun σ h => differentiableOn_tsum_of_summable_norm (sum h) (fun v => (differentiable_term _ v).differentiableOn)
    (isOpen_lt continuous_const continuous_re) fun v s m => term_le _ v m.out.le, fun s h => ((sum (by linarith)).of_norm_bounded fun v => term_le _ v le_rfl).hasSum⟩

end FormsAsCovers.Summit.Tempered.Quarter
