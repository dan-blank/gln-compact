import Mathlib
import ZilberPink.ModularCurves.LocalCount.Statements
import ZilberPink.ModularCurves.Analysis.TaylorEstimates

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.H.DeterminantStep₂

open MvPolynomial Finset Metric

noncomputable section





theorem pigeon {ι K : Type} [Fintype K] [DecidableEq ι] (B : Finset ι) (c : K → ι → ℂ)
    (Λd : ℝ) (hc : ∀ k, ∀ β ∈ B, ‖c k β‖ ≤ Λd) (X : ℕ) (hX : 1 ≤ X)
    (hcard : (2 * (⌈(X : ℝ) * (B.card * X * Λd)⌉₊ + 1) + 1) ^ (2 * Fintype.card K) <
      (X + 1) ^ B.card) :
    ∃ w : ι → ℤ, (∃ β ∈ B, w β ≠ 0) ∧ (∀ β, |w β| ≤ X) ∧
      ∀ k, ‖∑ β ∈ B, (w β : ℂ) * c k β‖ ≤ 2 / X := by
  classical
  set N : ℕ := ⌈(X : ℝ) * (B.card * X * Λd)⌉₊ + 1 with hN
  let S : (↥B → Fin (X + 1)) → K → ℂ := fun v k => ∑ β : ↥B, (((v β : ℕ) : ℂ)) * c k β
  let part : Bool → ℂ → ℝ := fun b z => if b then z.re else z.im
  let f : (↥B → Fin (X + 1)) → K × Bool → ℤ := fun v kb => ⌊(X : ℝ) * part kb.2 (S v kb.1)⌋
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hS : ∀ v k, ‖S v k‖ ≤ B.card * X * Λd := by
    intro v k
    calc ‖S v k‖ ≤ ∑ β : ↥B, ‖(((v β : ℕ) : ℂ)) * c k β‖ := norm_sum_le _ _
      _ ≤ ∑ _β : ↥B, (X : ℝ) * Λd := by
          refine Finset.sum_le_sum fun β _ => ?_
          rw [norm_mul, Complex.norm_natCast]
          have h1 : ((v β : ℕ) : ℝ) ≤ X := by exact_mod_cast Nat.lt_succ_iff.mp (v β).isLt
          have h2 := hc k β.1 β.2
          calc ((v β : ℕ) : ℝ) * ‖c k β‖ ≤ X * ‖c k β‖ :=
                mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
            _ ≤ X * Λd := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = B.card * X * Λd := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]; ring
  have hpart : ∀ b z, |part b z| ≤ ‖z‖ := by
    intro b z; cases b
    · exact Complex.abs_im_le_norm z
    · exact Complex.abs_re_le_norm z
  have hmaps : Set.MapsTo f (Finset.univ : Finset (↥B → Fin (X + 1)))
      (Fintype.piFinset fun _ : K × Bool => Finset.Icc (-(N : ℤ)) N) := by
    intro v _
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro kb
    rw [Finset.mem_Icc]
    have hp := (abs_le.mp ((hpart kb.2 (S v kb.1)).trans (hS v kb.1)))
    have hc1 : (X : ℝ) * (B.card * X * Λd) ≤ ⌈(X : ℝ) * (B.card * X * Λd)⌉₊ := Nat.le_ceil _
    have hX0 : (0 : ℝ) ≤ X := by positivity
    constructor
    · have := Int.sub_one_lt_floor ((X : ℝ) * part kb.2 (S v kb.1))
      have h3 : (X : ℝ) * (-(B.card * X * Λd)) ≤ X * part kb.2 (S v kb.1) :=
        mul_le_mul_of_nonneg_left hp.1 hX0
      have h4 : (-(N : ℤ) : ℝ) < ⌊(X : ℝ) * part kb.2 (S v kb.1)⌋ := by
        push_cast [hN]; linarith
      exact_mod_cast h4.le
    · have h3 : (X : ℝ) * part kb.2 (S v kb.1) ≤ X * (B.card * X * Λd) :=
        mul_le_mul_of_nonneg_left hp.2 hX0
      have h5 : (⌊(X : ℝ) * part kb.2 (S v kb.1)⌋ : ℝ) ≤ (N : ℤ) := by
        have := Int.floor_le ((X : ℝ) * part kb.2 (S v kb.1))
        push_cast [hN]; linarith
      exact_mod_cast h5
  have hct : (Fintype.piFinset fun _ : K × Bool => Finset.Icc (-(N : ℤ)) N).card <
      (Finset.univ : Finset (↥B → Fin (X + 1))).card := by
    rw [Fintype.card_piFinset, Finset.prod_const, Int.card_Icc, Finset.card_univ,
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
      Fintype.card_prod, Fintype.card_bool]
    have : (N + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
    rw [this, mul_comm (Fintype.card K) 2]
    exact hcard
  obtain ⟨v, -, v', -, hne, hfe⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hct hmaps
  let w : ι → ℤ := fun β => if h : β ∈ B then ((v ⟨β, h⟩ : ℕ) : ℤ) - ((v' ⟨β, h⟩ : ℕ) : ℤ) else 0
  refine ⟨w, ?_, ?_, ?_⟩
  · obtain ⟨b, hb⟩ := Function.ne_iff.mp hne
    refine ⟨b.1, b.2, ?_⟩
    simp only [w, dif_pos b.2]
    intro h0
    apply hb
    apply Fin.ext
    have : ((v b : ℕ) : ℤ) = ((v' b : ℕ) : ℤ) := by simpa using sub_eq_zero.mp h0
    exact_mod_cast this
  · intro β
    simp only [w]
    split_ifs with h
    · have h1 := Nat.lt_succ_iff.mp (v ⟨β, h⟩).isLt
      have h2 := Nat.lt_succ_iff.mp (v' ⟨β, h⟩).isLt
      rw [abs_le]; constructor <;> omega
    · simp
  · intro k
    have hsum : ∑ β ∈ B, (w β : ℂ) * c k β = S v k - S v' k := by
      rw [← Finset.sum_coe_sort B]
      simp only [S, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun β _ => ?_
      simp only [w, dif_pos β.2]
      push_cast; ring
    rw [hsum]
    have hX0 : (0 : ℝ) < X := by positivity
    have key : ∀ b, |part b (S v k - S v' k)| < 1 / X := by
      intro b
      have hf := congrFun hfe (k, b)
      simp only [f] at hf
      have := Int.abs_sub_lt_one_of_floor_eq_floor hf
      rw [← mul_sub] at this
      have hl : part b (S v k) - part b (S v' k) = part b (S v k - S v' k) := by
        cases b <;> simp [part]
      rw [hl, abs_mul, abs_of_pos hX0] at this
      rw [lt_div_iff₀ hX0]; linarith
    have h1 := key true
    have h2 := key false
    simp only [part, if_true, Bool.false_eq_true, if_false] at h1 h2
    calc ‖S v k - S v' k‖ ≤ |(S v k - S v' k).re| + |(S v k - S v' k).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ ≤ 2 / X := by rw [show (2 : ℝ) / X = 1 / X + 1 / X by ring]; linarith





theorem box_count_lt_vector_count (X bB e : ℕ) (Λd : ℝ) (hΛ : 0 ≤ Λd) (hX1 : 1 ≤ X)
    (hX : 2 * (bB : ℝ) * Λd + 6 ≤ X) (hB : 4 * e ≤ bB) (hB1 : 1 ≤ bB) :
    (2 * (⌈(X : ℝ) * (bB * X * Λd)⌉₊ + 1) + 1) ^ e < (X + 1) ^ bB := by
  rcases Nat.eq_zero_or_pos e with h0 | hpos
  · subst h0
    rw [pow_zero]
    exact Nat.one_lt_pow (by omega) (by omega)
  · have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX1
    have hc : (⌈(X : ℝ) * (bB * X * Λd)⌉₊ : ℝ) < (X : ℝ) * (bB * X * Λd) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h3 : (X : ℝ) ^ 3 ≤ ((X : ℝ) + 1) ^ 4 := by
      calc (X : ℝ) ^ 3 ≤ ((X : ℝ) + 1) ^ 3 := by gcongr; linarith
        _ ≤ ((X : ℝ) + 1) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h4 : (X : ℝ) ^ 2 * (2 * bB * Λd + 6) ≤ (X : ℝ) ^ 3 := by
      rw [show (X : ℝ) ^ 3 = (X : ℝ) ^ 2 * X by ring]
      exact mul_le_mul_of_nonneg_left hX (by positivity)
    have h5 : (1 : ℝ) ≤ (X : ℝ) ^ 2 := one_le_pow₀ hXr
    have hlt : ((2 * (⌈(X : ℝ) * (bB * X * Λd)⌉₊ + 1) + 1 : ℕ) : ℝ) < (((X + 1) ^ 4 : ℕ) : ℝ) := by
      push_cast
      nlinarith
    have hlt' : 2 * (⌈(X : ℝ) * (bB * X * Λd)⌉₊ + 1) + 1 < (X + 1) ^ 4 := by exact_mod_cast hlt
    calc (2 * (⌈(X : ℝ) * (bB * X * Λd)⌉₊ + 1) + 1) ^ e < ((X + 1) ^ 4) ^ e :=
          Nat.pow_lt_pow_left hlt' (by omega)
      _ = (X + 1) ^ (4 * e) := by rw [← pow_mul]
      _ ≤ (X + 1) ^ bB := Nat.pow_le_pow_right (by omega) hB

end

end ZilberPinkModularCurves.H.DeterminantStep₂
