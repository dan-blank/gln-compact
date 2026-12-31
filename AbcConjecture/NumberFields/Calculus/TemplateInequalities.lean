import AbcConjecture.NumberFields.Calculus.StepStatements
import AbcConjecture.NumberFields.Calculus.GridSizeBound

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.BlockC

theorem bound_th (k s : ℕ) (hk : 1 ≤ k) :
    thC k s = 1 / ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hr : eC k / (k : ℝ) ^ 2 = 1 / (12 * (k : ℝ) ^ 4) := by unfold eC; field_simp
  unfold thC cC qC
  rw [if_neg one_ne_zero, hr, div_pow, one_pow]
  unfold eC
  push_cast
  field_simp
  ring

theorem bound_X2 (k s : ℕ) (hk : 1 ≤ k) : 2 ≤ 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) := by
  have h1 : 1 ≤ k ^ 4 := Nat.one_le_pow _ _ hk
  have h2 : 2 ≤ k ^ 2 + k := by nlinarith
  have h3 : 1 ≤ (12 * k ^ 4) ^ (s - 1) := Nat.one_le_pow _ _ (by omega)
  calc 2 ≤ 960 * 1 * 2 * 1 := by norm_num
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl h1) h2) h3

theorem bound_gM (k s : ℕ) (hk : 1 ≤ k) :
    gM k s = k * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) := by
  unfold gM
  rw [bound_th k s hk, one_div, div_inv_eq_mul, ← Nat.cast_mul, Nat.ceil_natCast]

theorem bound_nu (k s : ℕ) (hk : 1 ≤ k) (hs : s ≤ k) : nuC k s 0 < 1 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hq : 0 < qC k := by unfold qC; positivity
  have hre : eC k / (k : ℝ) ^ 2 = 1 / (12 * (k : ℝ) ^ 4) := by unfold eC; field_simp
  have hr0 : 0 ≤ eC k / (k : ℝ) ^ 2 := by rw [hre]; positivity
  have hk4 : (k : ℝ) ≤ (k : ℝ) ^ 4 := by
    calc (k : ℝ) = k * 1 := by ring
      _ ≤ k * (k : ℝ) ^ 3 := by gcongr; exact one_le_pow₀ hk'
      _ = (k : ℝ) ^ 4 := by ring
  have hr1 : eC k / (k : ℝ) ^ 2 ≤ 1 := by
    rw [hre, div_le_one (by positivity)]; linarith
  have hkr : (k : ℝ) * (eC k / (k : ℝ) ^ 2) ≤ 1 / 12 := by
    rw [hre, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hterm : ∀ i ∈ Finset.Ioc 0 s,
      cC k s i ≤ 1 / (4 * qC k) * (eC k / (k : ℝ) ^ 2 + if i = s then 1 else 0) := by
    intro i hi
    rw [Finset.mem_Ioc] at hi
    unfold cC
    rw [if_neg (by omega)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    by_cases h : i = s
    · subst h; simp [hr0]
    · rw [if_neg h, add_zero]
      exact pow_le_of_le_one hr0 hr1 (by omega)
  have hsum : ∑ i ∈ Finset.Ioc 0 s, cC k s i ≤ 1 / (4 * qC k) * (k * (eC k / (k : ℝ) ^ 2) + 1) := by
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ioc, Finset.sum_ite_eq']
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hs' : ((s - 0 : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : s - 0 ≤ k)
    rw [nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_right hs' hr0
    split_ifs <;> linarith
  have hth : thC k s ≤ 1 / 2 := by
    rw [bound_th k s hk]
    apply one_div_le_one_div_of_le (by norm_num)
    exact_mod_cast bound_X2 k s hk
  have hqs : qC k * ∑ i ∈ Finset.Ioc 0 s, cC k s i ≤ (k * (eC k / (k : ℝ) ^ 2) + 1) / 4 := by
    calc _ ≤ qC k * (1 / (4 * qC k) * (k * (eC k / (k : ℝ) ^ 2) + 1)) :=
          mul_le_mul_of_nonneg_left hsum hq.le
      _ = _ := by field_simp
  unfold nuC
  linarith

theorem bound_c2 (k s : ℕ) (hk : 1 ≤ k) : 0 < thC k s := by
  have hX2 := bound_X2 k s hk
  have hXpos : (0 : ℝ) < ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1))
  rw [bound_th k s hk]
  exact one_div_pos.mpr hXpos

end AbcNumberFields.BlockC
