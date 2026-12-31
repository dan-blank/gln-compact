import ZilberPink.SiegelEffective.Statement

set_option autoImplicit false
namespace SiegelEffective.OptimalSubvarietyConstants

theorem exists_max {k D : ℕ} (U : ℕ) (hk : 0 < k) : ∃ x, x ^ k ≤ U ^ k * D ∧ x ≤ U * D ∧ ∀ y, y ^ k ≤ U ^ k * D → y ≤ x := by
  refine ⟨Nat.findGreatest (fun x => x ^ k ≤ U ^ k * D) (U * D),
    Nat.findGreatest_spec (P := fun x => x ^ k ≤ U ^ k * D) (Nat.zero_le _) (by simp [hk.ne']), Nat.findGreatest_le _,
    fun y hy => Nat.le_findGreatest ((Nat.pow_le_pow_iff_left hk.ne').1 (hy.trans ?_)) hy⟩
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.le_self_pow hk.ne' D)

theorem root {b k d C x : ℕ} (hb : 0 < b) (h : d ^ (k * b) ≤ C ^ (k * b) * (b * x ^ b)) : d ^ k ≤ C ^ k * (2 * x) := by
  rw [← Nat.pow_le_pow_iff_left hb.ne', mul_pow, mul_pow, ← pow_mul, ← pow_mul]
  refine h.trans ?_
  gcongr
  exact Nat.lt_two_pow_self.le

theorem nums {b e D z m C c u : ℕ} (hb : 0 < b) (he : 0 < e) (hD : 0 < D) (hz : 0 < z) (hc : 0 < c) (hC : C ≤ u ^ 2 * c)
    (h2 : 2 * z ≤ u) (h3 : (m + 1) ^ (m + 3) ≤ u) (h4 : m + 2 ≤ u) : ∃ d₀ n₀, 0 < d₀ ∧ d₀ ≤ u ^ 5 * c ^ 2 * D ∧
      (∀ d, d ^ (8 * e * b) ≤ C ^ (8 * e * b) * (b * (D * z * d) ^ b) → d ≤ d₀) ∧
      (∀ a, a ^ (8 * e * b) ≤ C ^ (8 * e * b) * (b * (D * z * d₀) ^ b) → a ≤ n₀) ∧
      (n₀ * (m + 1) ^ (m + 3) * ((m + 1) * (z * d₀) + 1)) ^ e ≤ (u ^ 16 * c ^ 5) ^ e * D := by
  have hu : 0 < u := by omega
  obtain ⟨d₀, a1, a2, a3⟩ := exists_max (D := D) (u ^ 5 * c ^ 2) (show 0 < 4 * e by omega)
  obtain ⟨n₀, b1, -, b3⟩ := exists_max (D := D) (u ^ 8 * c ^ 3) (show 0 < 4 * e by omega)
  have h0 : 0 < d₀ := a3 1 (by rw [one_pow]; exact Nat.succ_le_of_lt (by positivity))
  refine ⟨d₀, n₀, h0, a2, fun d h => ?_, fun a h => b3 a ?_, ?_⟩
  · rcases d.eq_zero_or_pos with rfl | hd
    · exact Nat.zero_le _
    refine a3 d (Nat.le_of_mul_le_mul_right ?_ hd)
    calc d ^ (4 * e) * d = d ^ (4 * e + 1) := by ring
      _ ≤ d ^ (8 * e) := Nat.pow_le_pow_right hd (by omega)
      _ ≤ C ^ (8 * e) * (2 * z) * D * d := (root hb h).trans_eq (by ring)
      _ ≤ (u ^ 2 * c) ^ (8 * e) * u ^ (4 * e) * D * d := by
        gcongr
        exact h2.trans (Nat.le_self_pow (by omega) u)
      _ = _ := by ring
  · rw [← Nat.pow_le_pow_iff_left two_ne_zero]
    calc (a ^ (4 * e)) ^ 2 = a ^ (8 * e) := by ring
      _ ≤ C ^ (8 * e) * (2 * z * d₀) * D := (root hb h).trans_eq (by ring)
      _ ≤ (u ^ 2 * c) ^ (8 * e) * ((u * (u ^ 5 * c ^ 2)) ^ (8 * e) * D) * D := by
        refine Nat.mul_le_mul_right _ (Nat.mul_le_mul (by gcongr) ?_)
        calc 2 * z * d₀ ≤ u * (u ^ 5 * c ^ 2 * D) := by gcongr
          _ = u * (u ^ 5 * c ^ 2) * D := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _)
      _ = _ := by ring
  · rw [← Nat.pow_le_pow_iff_left four_ne_zero]
    have h5 : (m + 1) * (z * d₀) + 1 ≤ u * (u * d₀) :=
      calc _ ≤ (m + 1) * (z * d₀) + z * d₀ := Nat.add_le_add_left (Nat.mul_pos hz h0) _
        _ = (m + 2) * (z * d₀) := by ring
        _ ≤ _ := by gcongr; omega
    calc _ ≤ ((n₀ * u * (u * (u * d₀))) ^ e) ^ 4 := by gcongr
      _ = n₀ ^ (4 * e) * d₀ ^ (4 * e) * u ^ (12 * e) * 1 := by ring
      _ ≤ ((u ^ 8 * c ^ 3) ^ (4 * e) * D) * ((u ^ 5 * c ^ 2) ^ (4 * e) * D) * u ^ (12 * e) * D ^ 2 := by
        gcongr
        exact Nat.succ_le_of_lt (by positivity)
      _ = _ := by ring

theorem cube_le {b : ℕ} (h : 16 ≤ b) : b ^ 3 ≤ 2 ^ b := by
  induction b, h using Nat.le_induction with
  | base => norm_num
  | succ b hb ih =>
    have : 16 * b ^ 2 ≤ b ^ 3 := by rw [pow_succ' b 2]; gcongr
    rw [pow_succ 2]
    nlinarith

theorem atoms {b M m : ℕ} (h : 16 ≤ b) (hM : M ≤ b) (hm : m ≤ b) : ∃ u, (m * (8 * M ^ 2)) ^ m ≤ u ∧ b ≤ u ∧
    2 * (2 * M ^ 2) ≤ u ∧ (m + 1) ^ (m + 3) ≤ u ∧ m + 2 ≤ u ∧ u ^ 2 ≤ powerTower 3 b := by
  have h1 := cube_le h
  have h2 : 16 * b ^ 2 ≤ 2 ^ b := le_trans (by rw [pow_succ' b 2]; gcongr) h1
  have h3 : 2 ^ b ≤ 2 ^ 2 ^ b := Nat.lt_two_pow_self.le
  have h4 : (2 ^ b) ^ (2 * b) ≤ 2 ^ 2 ^ b := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right two_pos (by nlinarith)
  have h5 : M ^ 2 ≤ b ^ 2 := by gcongr
  have h6 : b ≤ b ^ 2 := Nat.le_self_pow two_ne_zero b
  refine ⟨2 ^ 2 ^ b, le_trans ?_ h4, by omega, by omega, le_trans ?_ h4, by omega,
    le_trans (Nat.pow_le_pow_right (by positivity) (by norm_num)) (cube_le (by omega))⟩
  · calc _ ≤ (2 ^ b * 2 ^ b) ^ m := Nat.pow_le_pow_left (Nat.mul_le_mul (by omega) (by omega)) _
      _ ≤ (2 ^ b * 2 ^ b) ^ b := Nat.pow_le_pow_right (by positivity) hm
      _ = _ := by ring
  · exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by positivity) (by omega))

theorem omega_le {u c t : ℕ} (h : u ^ 2 ≤ t) (hc : 0 < c) : u ^ 16 * c ^ 5 ≤ (t * c) ^ 8 :=
  calc _ = (u ^ 2) ^ 8 * c ^ 5 := by ring
    _ ≤ t ^ 8 * c ^ 8 := Nat.mul_le_mul (by gcongr) (Nat.pow_le_pow_right hc (by norm_num))
    _ = _ := by ring

end SiegelEffective.OptimalSubvarietyConstants
