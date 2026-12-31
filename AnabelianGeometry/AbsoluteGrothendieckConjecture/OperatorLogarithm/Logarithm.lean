import Mathlib

namespace AbsoluteGrothendieck

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [IsUltrametricDist 𝕜]

theorem norm_natCast_eq_one_of_coprime {p : ℕ} (hp1 : 1 < p) (hpn : ‖(p : 𝕜)‖ = (p : ℝ)⁻¹) {u : ℕ}
    (hu : Nat.Coprime u p) : ‖(u : 𝕜)‖ = 1 := by
  refine le_antisymm (IsUltrametricDist.norm_natCast_le_one 𝕜 u) ?_
  have h := Nat.gcd_eq_gcd_ab u p
  rw [Nat.Coprime.gcd_eq_one hu] at h
  have h' : (1 : 𝕜) = (u : 𝕜) * ((Nat.gcdA u p : ℤ) : 𝕜) + (p : 𝕜) * ((Nat.gcdB u p : ℤ) : 𝕜) := by
    have := congrArg (fun z : ℤ => (z : 𝕜)) h
    push_cast at this
    exact this
  have hle := IsUltrametricDist.norm_add_le_max ((u : 𝕜) * ((Nat.gcdA u p : ℤ) : 𝕜))
    ((p : 𝕜) * ((Nat.gcdB u p : ℤ) : 𝕜))
  rw [← h', norm_one, norm_mul, norm_mul, hpn] at hle
  have ha := IsUltrametricDist.norm_intCast_le_one 𝕜 (Nat.gcdA u p)
  have hb := IsUltrametricDist.norm_intCast_le_one 𝕜 (Nat.gcdB u p)
  have hpi : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp1)
  by_contra hlt
  rw [not_le] at hlt
  have h1 : ‖(u : 𝕜)‖ * ‖((Nat.gcdA u p : ℤ) : 𝕜)‖ < 1 := by
    calc _ ≤ ‖(u : 𝕜)‖ * 1 := mul_le_mul_of_nonneg_left ha (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact hlt
  have h2 : (p : ℝ)⁻¹ * ‖((Nat.gcdB u p : ℤ) : 𝕜)‖ < 1 := by
    calc _ ≤ (p : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left hb (by positivity)
      _ < 1 := by rw [mul_one]; exact hpi
  exact absurd hle (not_le.2 (max_lt h1 h2))

theorem one_le_mul_norm_natCast₂ {p : ℕ} (hp : p.Prime) (hpn : ‖(p : 𝕜)‖ = (p : ℝ)⁻¹) {m : ℕ}
    (hm : m ≠ 0) : 1 ≤ (m : ℝ) * ‖(m : 𝕜)‖ := by
  obtain ⟨v, u, hpu, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm p hp.ne_one
  have hcop : Nat.Coprime u p := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 hpu)
  have hu0 : u ≠ 0 := by rintro rfl; exact hpu (dvd_zero p)
  have hu1 : (1 : ℝ) ≤ u := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hu0
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  simp only [Nat.cast_mul, Nat.cast_pow]
  rw [norm_mul, norm_pow, hpn, norm_natCast_eq_one_of_coprime hp.one_lt hpn hcop, mul_one, inv_pow,
    mul_comm ((p : ℝ) ^ v) (u : ℝ), mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  exact hu1

end

end AbsoluteGrothendieck
