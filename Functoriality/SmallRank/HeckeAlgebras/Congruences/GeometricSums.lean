import Functoriality.SmallRank.HeckeAlgebras.Congruences.Statement

namespace CellEstimates.HeckeCongruences
open Finset

lemma geom_Ico (x : ℂ) (t : ℕ) (ht : 0 < t) (hx : x ^ t = 1) :
    ∑ i ∈ Ico 1 t, x ^ i = if x = 1 then (t : ℂ) - 1 else -1 := by
  have h : ∑ i ∈ range t, x ^ i = 1 + ∑ i ∈ Ico 1 t, x ^ i := by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot ht]; simp
  split_ifs with h1
  · subst h1; simp [Nat.cast_sub ht]
  · have h2 := mul_geom_sum x t
    rw [hx, sub_self] at h2
    have h3 := (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr h1)
    rw [h3] at h
    linear_combination -h

lemma sum_pow_coprime {N : ℕ} (hN : N ≠ 0) {J : Type} (s : Finset J) (ξ : J → ℂ)
    (hξ : ∀ j ∈ s, ξ j ^ N = 1) (h0 : ∑ j ∈ s, ξ j = 0) (k : ℕ) (hk : k.Coprime N) :
    ∑ j ∈ s, ξ j ^ k = 0 := by
  haveI : NeZero N := ⟨hN⟩
  have hζ := Complex.isPrimitiveRoot_exp N hN
  set ζ := Complex.exp (2 * Real.pi * Complex.I / N)
  have ha : ∀ j ∈ s, ∃ a : ℕ, ζ ^ a = ξ j := fun j hj => by
    obtain ⟨a, -, ha⟩ := hζ.eq_pow_of_pow_eq_one (hξ j hj); exact ⟨a, ha⟩
  choose! a ha using ha
  let P : Polynomial ℚ := ∑ j ∈ s, Polynomial.X ^ a j
  have hP : Polynomial.aeval ζ P = 0 := by
    rw [← h0]; simp only [P, map_sum, map_pow, Polynomial.aeval_X]
    exact sum_congr rfl ha
  have hd := minpoly.dvd ℚ ζ hP
  have hpos : 0 < N := Nat.pos_of_ne_zero hN
  rw [← Polynomial.cyclotomic_eq_minpoly_rat hζ hpos,
    Polynomial.cyclotomic_eq_minpoly_rat (hζ.pow_of_coprime k hk) hpos] at hd
  have h2 := Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hd (minpoly.aeval ℚ (ζ ^ k))
  rw [← h2]; simp only [P, map_sum, map_pow, Polynomial.aeval_X]
  refine sum_congr rfl fun j hj => ?_
  rw [← ha j hj, ← pow_mul, ← pow_mul, mul_comm]

theorem shortSum : ShortSum := by
  intro t₁ t₂ h1 h2 hne J s ξ hξ hpos hlt h0
  classical
  obtain ⟨j₀, hj₀⟩ := card_pos.mp hpos
  have hN : t₁ * t₂ ≠ 0 := mul_ne_zero h1.ne_zero h2.ne_zero
  have hne0 : ξ j₀ ≠ 0 := by
    intro h; have := hξ j₀ hj₀; rw [h, zero_pow hN] at this; exact zero_ne_one this
  let η : J → ℂ := fun j => ξ j / ξ j₀
  have hη : ∀ j ∈ s, η j ^ (t₁ * t₂) = 1 := fun j hj => by
    simp only [η, div_pow, hξ j hj, hξ j₀ hj₀, div_one]
  have hη0 : ∑ j ∈ s, η j = 0 := by simp only [η, ← sum_div, h0, zero_div]
  have hcop : t₁.Coprime t₂ := (Nat.coprime_primes h1 h2).mpr hne
  have key : ∀ a ∈ Ico 1 t₁, ∀ b ∈ Ico 1 t₂, ∑ j ∈ s, (η j ^ t₂) ^ a * (η j ^ t₁) ^ b = 0 := by
    intro a ha b hb
    rw [mem_Ico] at ha hb
    have hc : (t₂ * a + t₁ * b).Coprime (t₁ * t₂) := by
      refine Nat.Coprime.mul_right ?_ ?_
      · rw [Nat.coprime_add_mul_left_left]
        exact Nat.Coprime.mul_left hcop.symm
          ((Nat.coprime_of_lt_prime (by omega) ha.2 h1).symm)
      · rw [add_comm, Nat.coprime_add_mul_left_left]
        exact Nat.Coprime.mul_left hcop ((Nat.coprime_of_lt_prime (by omega) hb.2 h2).symm)
    rw [← sum_pow_coprime hN s η hη hη0 _ hc]
    refine sum_congr rfl fun j _ => ?_
    rw [pow_add, pow_mul, pow_mul]
  let c : J → ℤ := fun j =>
    (if η j ^ t₂ = 1 then (t₁ : ℤ) - 1 else -1) * (if η j ^ t₁ = 1 then (t₂ : ℤ) - 1 else -1)
  have hc : ((∑ j ∈ s, c j : ℤ) : ℂ) = 0 := by
    have : ∑ a ∈ Ico 1 t₁, ∑ b ∈ Ico 1 t₂, ∑ j ∈ s, (η j ^ t₂) ^ a * (η j ^ t₁) ^ b = 0 :=
      sum_eq_zero fun a ha => sum_eq_zero fun b hb => key a ha b hb
    rw [← this]
    simp_rw [sum_comm (s := Ico 1 t₂) (t := s)]
    rw [sum_comm, Int.cast_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [← sum_mul_sum, geom_Ico _ _ h1.pos (by rw [← pow_mul, mul_comm]; exact hη j hj),
      geom_Ico _ _ h2.pos (by rw [← pow_mul]; exact hη j hj)]
    simp only [c]; split_ifs <;> push_cast <;> ring
  have hc' : ∑ j ∈ s, c j = 0 := by exact_mod_cast hc
  rw [← add_sum_erase s c hj₀] at hc'
  have hj : c j₀ = ((t₁ : ℤ) - 1) * ((t₂ : ℤ) - 1) := by simp [c, η, hne0]
  have p1 : (2 : ℤ) ≤ t₁ := by exact_mod_cast h1.two_le
  have p2 : (2 : ℤ) ≤ t₂ := by exact_mod_cast h2.two_le
  set M : ℤ := max (t₁ : ℤ) t₂ - 1 with hM
  have hM1 : (t₁ : ℤ) - 1 ≤ M := by have := le_max_left (t₁ : ℤ) t₂; omega
  have hM2 : (t₂ : ℤ) - 1 ≤ M := by have := le_max_right (t₁ : ℤ) t₂; omega
  have hlow : ∀ j ∈ s.erase j₀, -M ≤ c j := by
    intro j _; simp only [c]; split_ifs <;> nlinarith
  have hs := card_nsmul_le_sum _ _ _ hlow
  rw [card_erase_of_mem hj₀, nsmul_eq_mul, Nat.cast_sub hpos] at hs
  have l1 : (s.card : ℤ) < t₁ := by exact_mod_cast lt_of_lt_of_le hlt (min_le_left _ _)
  have l2 : (s.card : ℤ) < t₂ := by exact_mod_cast lt_of_lt_of_le hlt (min_le_right _ _)
  have l0 : (0 : ℤ) < s.card := by exact_mod_cast hpos
  rcases max_choice (t₁ : ℤ) t₂ with h | h <;> rw [h] at hM <;> push_cast at hs <;> nlinarith

end CellEstimates.HeckeCongruences
