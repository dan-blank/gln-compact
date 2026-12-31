import ZilberPink.Siegel.HeightBound.ArithmeticStatements
set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.SiegelHeightBound
open Matrix Complex
open SiegelZilberPink.MumfordTateComplexityBound (Fld ThetaPointInField House)

theorem root_eq {F : Type} [Field F] (O : ValuationSubring F) {n : ℕ} (hn : O.valuation (n : F) = 1) {a b : F}
    (ha : a ^ n = 1) (hb : b ^ n = 1) (h : O.valuation (a - b) < 1) : a = b := by
  have n0 : n ≠ 0 := by rintro rfl; simp at hn
  have va : O.valuation a = 1 := by
    have := congrArg O.valuation ha
    rw [map_pow, map_one] at this
    exact (pow_eq_one_iff_of_nonneg zero_le' n0).1 this
  have vb : O.valuation b = 1 := by
    have := congrArg O.valuation hb
    rw [map_pow, map_one] at this
    exact (pow_eq_one_iff_of_nonneg zero_le' n0).1 this
  have b0 : b ≠ 0 := by rintro rfl; simp at vb
  by_contra hne
  set η := a / b with hη
  have η1 : η ≠ 1 := fun e => hne (by rwa [hη, div_eq_one_iff_eq b0] at e)
  have ηn : η ^ n = 1 := by rw [hη, div_pow, ha, hb, div_one]
  have vη : O.valuation η = 1 := by rw [hη, map_div₀, va, vb, div_one]
  have v1 : O.valuation (η - 1) < 1 := by
    have : η - 1 = (a - b) / b := by rw [hη]; field_simp
    rw [this, map_div₀, vb, div_one]; exact h
  have vi : ∀ i : ℕ, O.valuation (η ^ i - 1) < 1 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have : η ^ (i + 1) - 1 = η * (η ^ i - 1) + (η - 1) := by ring
      rw [this]
      refine O.valuation.map_add_lt ?_ v1
      rw [map_mul, vη, one_mul]; exact ih
  have s0 : ∑ i ∈ Finset.range n, η ^ i = 0 := by
    have := mul_geom_sum η n
    rw [ηn, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 η1)
  have : ∑ i ∈ Finset.range n, (η ^ i - 1) = -(n : F) := by
    rw [Finset.sum_sub_distrib, s0]; simp
  have h2 := O.valuation.map_sum_lt (s := Finset.range n) (f := fun i => η ^ i - 1) one_ne_zero fun i _ => vi i
  rw [this, Valuation.map_neg, hn] at h2
  exact lt_irrefl _ h2

theorem val_coprime {F : Type} [Field F] (O : ValuationSubring F) {p n : ℕ} (hp : O.valuation (p : F) < 1)
    (h : p.Coprime n) : O.valuation (n : F) = 1 := by
  refine le_antisymm ((O.valuation_le_one_iff _).2 (natCast_mem O n)) (not_lt.1 fun hn => ?_)
  obtain ⟨a, b, e⟩ := Nat.isCoprime_iff_coprime.2 h
  have e' : (a : F) * p + b * n = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → F) e
  have h1 : ∀ (c : ℤ) (x : F), O.valuation x < 1 → O.valuation ((c : F) * x) < 1 := fun c x hx => by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (intCast_mem O c))) hx
  have := O.valuation.map_add_lt (h1 a _ hp) (h1 b _ hn)
  rw [e', map_one] at this
  exact lt_irrefl _ this

theorem ex_root {n : ℕ} (hn : n ≠ 0) : ex (1 / (n : ℂ)) ^ n = 1 := by
  have : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [ex, ← Complex.exp_nat_mul]
  have e : (n : ℂ) * (2 * Real.pi * I * (1 / n)) = 2 * Real.pi * I := by field_simp
  rw [e, Complex.exp_two_pi_mul_I]

theorem Ine.fix {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : Ine O σ) {n : ℕ} (hn : O.valuation (n : ℂ) = 1) {a : ℂ}
    (ha : a ^ n = 1) : σ a = a := by
  have n0 : n ≠ 0 := by rintro rfl; simp at hn
  have va : O.valuation a = 1 := by
    have := congrArg O.valuation ha
    rw [map_pow, map_one] at this
    exact (pow_eq_one_iff_of_nonneg zero_le' n0).1 this
  refine root_eq O hn (by rw [← map_pow, ha, map_one]) ha (h a ?_ ((O.valuation_le_one_iff _).1 va.le))
  exact (IsIntegral.of_pow (Nat.pos_of_ne_zero n0) (by rw [ha]; exact isIntegral_one)).isAlgebraic

theorem num_ht {h A0 D1 D2 C Pc A s : ℝ} (h0 : 0 ≤ h) (hA0 : 0 ≤ A0) (d1 : 1 ≤ D1) (d2 : 1 ≤ D2) (hC : 0 ≤ C) (hP : 0 ≤ Pc)
    (hA : A = 2 * (A0 + 1) * (D1 * D2)) (h1 : h ≤ A0 * D1 * (1 + D2 * s)) (hs : s ≤ C + (h / A + Pc)) :
    h ≤ A * (1 + C + Pc) := by
  have dd : 0 < D1 * D2 := by positivity
  have Apos : 0 < A := by rw [hA]; positivity
  have e : A * (h / A) = h := by field_simp
  have q0 : 0 ≤ h / A := by positivity
  have a1 : A0 * D1 * (1 + D2 * s) ≤ A0 * D1 * (D2 * (1 + C + (h / A + Pc))) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ D2)]
  have a2 : 2 * (A0 * D1 * (D2 * (1 + C + (h / A + Pc)))) ≤ A * (1 + C + (h / A + Pc)) := by
    have : 0 ≤ D1 * D2 * (1 + C + (h / A + Pc)) := by positivity
    calc _ = 2 * A0 * (D1 * D2 * (1 + C + (h / A + Pc))) := by ring
      _ ≤ 2 * (A0 + 1) * (D1 * D2 * (1 + C + (h / A + Pc))) := by nlinarith
      _ = 2 * (A0 + 1) * (D1 * D2) * (1 + C + (h / A + Pc)) := by ring
      _ = _ := by rw [← hA]
  nlinarith

end SiegelZilberPink.SiegelHeightBound
