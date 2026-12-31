import Mathlib
import AnabelianGeometry.Foundations.Algebra.SparseExponentFamilies.Defs

namespace PadicSections
namespace G
namespace RelationPPartDivision

open LevelCasts SparseExponentFamily

variable {q : ℕ} {r : ℕ}

theorem div_one {p : ℕ} (hp : p.Prime) (hq : 1 ≤ q) (hpq : p ∣ q)
    (e : Fin r → Fin 3 → (n : ℕ) → ZMod (q ^ n - 1)) (T : Finset (Fin r)) (i0 : Fin r)
    (K : ℤ) (hK : K ≠ 0) (b : Fin r → ℤ) (hb : ∀ i, i ∉ T → b i = 0)
    (hrel : (fun w n => (K : ZMod (q ^ n - 1)) * e i0 w n +
        ∑ i, (b i : ZMod (q ^ n - 1)) * e i w n) ∈ SparseExponentFamilies q (Fin 3)) :
    ∃ N0 : ℕ, 1 ≤ N0 ∧ ¬ p ∣ N0 ∧ ∃ a0 : ℕ, ∀ m, a0 ≤ m → ∃ B : Fin r → ℤ,
      (∀ i, i ∉ T → B i = 0) ∧
      (fun w n => (N0 : ZMod (q ^ n - 1)) * e i0 w n -
        ∑ i, (B i : ZMod (q ^ n - 1)) * (PowModPowSubOne q n (-(m : ZMod n)) * e i w n)) ∈ SparseExponentFamilies q (Fin 3) := by
  obtain ⟨a, N0, hN0, hKa⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hK) p
    hp.ne_one
  have hN0pos : 1 ≤ N0 := by
    rcases Nat.eq_zero_or_pos N0 with h | h
    · exact absurd (h ▸ dvd_zero p) hN0
    · exact h
  refine ⟨N0, hN0pos, hN0, a, fun m ham => ?_⟩
  have hdvd : p ^ a ∣ q ^ m :=
    (pow_dvd_pow_of_dvd hpq a).trans (pow_dvd_pow q ham)
  obtain ⟨R, hR⟩ := hdvd
  have hsig : K.sign * K.sign = 1 := by
    rcases lt_or_gt_of_ne hK with h | h
    · rw [Int.sign_eq_neg_one_of_neg h]; rfl
    · rw [Int.sign_eq_one_of_pos h]; rfl
  have hint : K.sign * (R : ℤ) * K = (q : ℤ) ^ m * N0 := by
    have h1 : K.sign * (R : ℤ) * K = K.sign * R * (K.sign * (K.natAbs : ℤ)) := by
      rw [Int.sign_mul_natAbs]
    have h2 : ((q ^ m : ℕ) : ℤ) = ((p ^ a * R : ℕ) : ℤ) := by rw [hR]
    push_cast at h2
    rw [h2, h1, hKa]; push_cast
    linear_combination ((p : ℤ) ^ a * (N0 : ℤ) * (R : ℤ)) * hsig
  refine ⟨fun i => -(K.sign * R * b i), fun i hi => by simp [hb i hi], ?_⟩
  have hmem := mul_int_mem (K.sign * R) (shift_mem hq (cpt_neg_natCast m) hrel)
  refine congr_mem (fun n hn w => ?_) hmem
  have hu := QP_neg_mul_pow_eq_one hq hn m
  have hc : ((K.sign : ℤ) : ZMod (q ^ n - 1)) * (R : ZMod (q ^ n - 1)) * (K : ZMod (q ^ n - 1)) =
      (q : ZMod (q ^ n - 1)) ^ m * (N0 : ZMod (q ^ n - 1)) := by
    have := congrArg (fun z : ℤ => (z : ZMod (q ^ n - 1))) hint
    push_cast at this
    exact this
  have hS : ((K.sign * R : ℤ) : ZMod (q ^ n - 1)) * (PowModPowSubOne q n (-(m : ZMod n)) *
      ∑ i, (b i : ZMod (q ^ n - 1)) * e i w n) =
      ∑ i, ((K.sign * R * b i : ℤ) : ZMod (q ^ n - 1)) * (PowModPowSubOne q n (-(m : ZMod n)) * e i w n) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    push_cast; ring
  simp only [Int.cast_neg, neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add]
  rw [mul_add, mul_add, hS]
  push_cast
  linear_combination (PowModPowSubOne q n (-(m : ZMod n)) * e i0 w n) * hc +
    ((N0 : ZMod (q ^ n - 1)) * e i0 w n) * hu

end RelationPPartDivision
end G
end PadicSections
