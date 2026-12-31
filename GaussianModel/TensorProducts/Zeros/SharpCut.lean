import GaussianModel.TensorProducts.Zeros.OscillatingProfiles

noncomputable section
namespace GaussianTensorProducts.Zeros
open Filter Topology Asymptotics Real Finset MeasureTheory FourierTransform
open GaussianFoundations.HeckeCharacters₂ (primed)
open scoped ContDiff

variable {g h : ℝ → ℂ} {a : ℕ → ℂ} {A : ℝ} {q : ℕ}

namespace Datum
variable (D : Datum q)

theorem exists_sum (a α t) : ∃ (J : Type) (s : Finset J) (c : J → ℂ) (x : J → ℝ), ∀ g : ℝ → ℂ, (∀ u < α, g u = 0) → D.both (smoothed a g) t = ∑ j ∈ s, c j * g (x j) :=
  ⟨_, univ.sigma fun x => Iic ⌊exp (t + D.gap x - α)⌋₊, fun j => D.weight j.1 * exp (-(t + D.gap j.1)) * primed a j.2, fun j => t + D.gap j.1 - log j.2, fun g z => by
    simp only [both_apply, smoothed, (hasSum_cut _ z _).tsum_eq, sum_sigma, mul_sum, mul_assoc]⟩

variable (l : ∀ p, ‖a p‖ ≤ A) (H : ∀ ε > 0, ∀ᶠ t in atTop, ∀ y θ θ', |y| ≤ exp t → D.Small a (exp (ε * t)) t y θ θ')
include l

end Datum

theorem irrational_log {p : ℕ} (a : p.Prime) (b : q.Prime) (ne : p ≠ q) : Irrational (log q / log p) := by
  rintro ⟨r, e⟩
  have x := log_pos (Nat.one_lt_cast.2 a.one_lt)
  obtain ⟨n, h⟩ := Int.eq_ofNat_of_zero_le (Rat.num_nonneg.2 (Rat.cast_nonneg.1 (le_of_le_of_eq (by positivity) e.symm)))
  rw [Rat.cast_def, h, div_eq_div_iff (by positivity) x.ne', mul_comm (log q), Int.cast_natCast, ← log_pow, ← log_pow] at e
  have : p ^ n = q ^ r.den := mod_cast log_injOn_pos (Set.mem_Ioi.2 (pow_pos (Nat.cast_pos.2 a.pos) _)) (Set.mem_Ioi.2 (pow_pos (Nat.cast_pos.2 b.pos) _)) e
  exact ne (Nat.prime_eq_prime_of_dvd_pow b a (this ▸ dvd_pow_self q r.den_ne_zero)).symm

end GaussianTensorProducts.Zeros
