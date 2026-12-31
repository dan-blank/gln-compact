import GaussianModel.FormsAsCovers.NearClass.CrossingNumbers.Node

namespace FormsAsCovers.Near.Cross
open Filter Tests Tests.Space Tests.Sheaves Finset
open MvPolynomial (X C)
variable {P Λ ι L : Type} [PseudoMetricSpace Λ] {k : ℕ} {Y : Space P} (π : Patch Y k Λ) {w v φ ψ : Weight Λ} {W B D Z z u ξ Ω : P → ℝ}

noncomputable def factor (m : ℕ) : ℝ := (-1) ^ m / (2 * m).choose m

theorem factor_ne (m) : factor m ≠ 0 := div_ne_zero (by simp) (Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne')

theorem pow_mul_geom {R : Type*} [CommRing R] [Algebra ℝ R] {a b : R} {m : ℕ} (x : a ^ (m + 1) = 0) (y : b ^ (m + 1) = 0) :
    a ^ m * geom (m + 1) a (-b) = algebraMap ℝ R (factor m) * (a + b) ^ (2 * m) := by
  have e : algebraMap ℝ R (factor m) * (2 * m).choose m = (-1) ^ m := by
    rw [← map_natCast (algebraMap ℝ R), ← map_mul, factor, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne')]; simp
  rw [add_pow, sum_eq_single_of_mem m (mem_range.2 (by omega)) fun i _ ne => ?_, geom_succ, show 2 * m - m = m by omega, neg_pow b]
  · linear_combination geom m a (-b) * x - a ^ m * b ^ m * e
  obtain l | l := ne.lt_or_gt
  exacts [by simp [pow_eq_zero_of_le (show m + 1 ≤ 2 * m - i by omega) y], by simp [pow_eq_zero_of_le l x]]

noncomputable def top (w : Weight Λ) : Poly P := X (weigh π.label w π.e) * X π.e ^ (2 * (k - 1))

variable {A : Atlas Y k Λ ι L} (N : A.Net) {f g v φ ψ : L → ℝ} {S S' : Set L} {c c' : ℝ} {H : P → ℝ} {m : ℕ} (bounded : N.Bounded H m)
include bounded

end FormsAsCovers.Near.Cross
