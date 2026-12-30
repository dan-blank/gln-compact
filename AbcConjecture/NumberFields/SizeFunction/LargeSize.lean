import AbcConjecture.NumberFields.SizeFunction.SizeInequalities
import AbcConjecture.NumberFields.TowerBound.Bounds
import AbcConjecture.NumberFields.Calculus.TemplateInequalities
import AbcConjecture.NumberFields.Calculus.LastStageVanishing

namespace AbcNumberFields.BlockC.Sized
open AbcFoundations AbcFoundations.WittJets.WittPolynomials

section powers
variable {a k s : ℕ}

theorem quartic_le (k : ℕ) : 16 * k ^ 4 + 16 * k ^ 3 + 16 ≤ (2 * k + 2) ^ 4 := by
  have : (2 * k + 2) ^ 4 = 16 * k ^ 4 + 16 * k ^ 3 + 16 + (48 * k ^ 3 + 96 * k ^ 2 + 64 * k) := by ring
  omega

theorem inv_theta_le (hk : 1 ≤ k) (hs : s ≤ a) :
    960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) ≤ (2 * k + 2) ^ (4 * a + 11) := by
  have q := quartic_le k
  have h₁ : 960 ≤ (2 * k + 2) ^ 5 := le_trans (by norm_num) (Nat.pow_le_pow_left (show 4 ≤ 2 * k + 2 by omega) 5)
  have h₂ : k ^ 2 + k ≤ (2 * k + 2) ^ 2 := by nlinarith
  have h₃ : (12 * k ^ 4) ^ (s - 1) ≤ ((2 * k + 2) ^ 4) ^ a :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by positivity) (by omega))
  calc _ ≤ (2 * k + 2) ^ 5 * (2 * k + 2) ^ 4 * (2 * k + 2) ^ 2 * ((2 * k + 2) ^ 4) ^ a :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h₁ (by omega)) h₂) h₃
    _ = _ := by rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add, add_comm _ (4 * a)]

theorem grid_le {d n : ℕ} (hk : 1 ≤ k) (hs : s ≤ a) (hd : d ≤ a) (hn : n ≤ a) :
    gB d n k s ≤ (2 * k + 2) ^ ((4 * a + 14) * 3 ^ (a * a)) := by
  have h₁ : gB d n k s ≤ iteratedQuadraticBound (a * a) (gM k s) := c2b.1 (n * d) (a * a) _ _ (Nat.mul_le_mul hn hd) le_rfl
  have h₂ : 8 * gM k s + 8 ≤ (2 * k + 2) ^ (4 * a + 14) := by
    have hX := Nat.mul_le_mul_left k (inv_theta_le hk hs)
    have h1 : 1 ≤ (2 * k + 2) ^ (4 * a + 11) := Nat.one_le_pow _ _ (by omega)
    have h3 : 8 * k + 8 ≤ (2 * k + 2) ^ 3 := by
      have : (2 * k + 2) ^ 3 = 8 * k + 8 + (8 * k ^ 3 + 24 * k ^ 2 + 16 * k) := by ring
      omega
    rw [bound_gM k s hk, show 4 * a + 14 = 3 + (4 * a + 11) by ring, pow_add]
    refine le_trans ?_ (Nat.mul_le_mul_right _ h3)
    rw [add_mul, mul_assoc 8 k]
    omega
  rw [pow_mul]
  exact (h₁.trans (c2b.2 _ _)).trans (Nat.pow_le_pow_left h₂ _)

theorem accumulatedError_le_pow (hk : 1 ≤ k) (hs : s ≤ a) : rB k s s ≤ ((2 * k + 2 : ℕ) : ℝ) ^ (4 * (a + 1) + (4 * a + 11)) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have he : (k : ℝ) ^ 2 / (3 * eC k) = 4 * (k : ℝ) ^ 4 := by unfold eC; field_simp; ring
  have hc : cC k s 1 * eC k = 20 * (k : ℝ) ^ 2 * thC k s := by unfold thC; field_simp
  have q := quartic_le k
  have hN : (4 * k ^ 4 + 2) ^ (s + 1) * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤
      (2 * k + 2) ^ (4 * (a + 1) + (4 * a + 11)) := by
    rw [pow_add (2 * k + 2) (4 * (a + 1)), pow_mul]
    exact Nat.mul_le_mul
      ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by positivity) (by omega))) (inv_theta_le hk hs)
  unfold rB
  rw [he, hc, bound_th k s hk, mul_one_div, div_div_eq_mul_div]
  refine (div_le_self (by positivity) (by nlinarith)).trans ?_
  exact_mod_cast hN
end powers

end AbcNumberFields.BlockC.Sized
