import Mathlib

noncomputable section

open Polynomial

namespace PadicSections
namespace G
namespace TwoByTwoEigenvalues

theorem nthRoots_psum {K : Type} [Field K] [IsAlgClosed K] [CharZero K] (d : ℕ) (e : K)
    (m : ℕ) (hm : 1 ≤ m) :
    ((nthRoots d e).map (· ^ m)).sum = if d ∣ m then (d : K) * e ^ (m / d) else 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : ¬ (0 ∣ m) := by rw [Nat.zero_dvd]; omega
    rw [if_neg this, nthRoots, pow_zero, ← C_1, ← C_sub, roots_C]
    simp
  · haveI : NeZero (d : K) := ⟨by exact_mod_cast hd.ne'⟩
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq e hd
    obtain ⟨ζ, hζr⟩ := IsAlgClosed.exists_root (cyclotomic d K)
      (by rw [degree_cyclotomic]; exact_mod_cast (Nat.totient_pos.2 hd).ne')
    have hζ : IsPrimitiveRoot ζ d := (isRoot_cyclotomic_iff).1 hζr
    rw [hζ.nthRoots_eq hα, Multiset.map_map]
    change (∑ i ∈ Finset.range d, (fun x : K => x ^ m) (ζ ^ i * α)) = _
    have hterm : ∀ i, (fun x : K => x ^ m) (ζ ^ i * α) = (ζ ^ m) ^ i * α ^ m := by
      intro i
      simp only
      rw [mul_pow, ← pow_mul, mul_comm i m, pow_mul]
    simp only [hterm]
    rw [← Finset.sum_mul]
    split_ifs with hdm
    · have h1 : ζ ^ m = 1 := (hζ.pow_eq_one_iff_dvd m).2 hdm
      rw [h1]
      simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      rw [← hα, ← pow_mul, Nat.mul_div_cancel' hdm]
    · have h1 : ζ ^ m ≠ 1 := fun h => hdm ((hζ.pow_eq_one_iff_dvd m).1 h)
      rw [geom_sum_eq h1, ← pow_mul, mul_comm m d, pow_mul, hζ.pow_eq_one, one_pow, sub_self,
        zero_div, zero_mul]

end TwoByTwoEigenvalues
end G
end PadicSections
