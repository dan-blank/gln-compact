import GaussianModel.SteinbergRankThree.Automorphic.SecondMoment.SingleTwistBound

noncomputable section

namespace SteinbergRankThree.Analysis.Second

open NumberField Filter MeasureTheory Finset Real Module
open Complex (I)
open Automorphic.Fourth.Mellin (raise primitive_raise archSize_raise one_le_archSize raise_𝔪 archSize_le)

variable {F : Type} [Field F] [NumberField F] {S : Finset (Place F)} (A : Series S) {ψ : Hecke F} {δ Z : ℝ}

def energy (ψ : Hecke F) (T : ℝ) : ℝ := ∫ t in T..T + 1, ‖A.L ψ (1 / 2 + t * I)‖ ^ 2

def blur (Z : ℝ) (ψ : Hecke F) (T : ℝ) : ℝ := ∫ t, rexp (-t ^ 2) * ‖poly Z A.coeff ψ (T + t)‖ ^ 2

theorem blur_nonneg (Z ψ T) : 0 ≤ blur A Z ψ T := by unfold blur; positivity

theorem mass_mul_norm_twist (Z) (c : Ideal (𝓞 F) → ℂ) (u : ℝ) : mass Z (fun 𝔫 => c 𝔫 * Complex.exp (-(u * I) * Real.log 𝔫.absNorm)) = mass Z c := by
  simp only [mass, norm_mul, norm_exp_neg_mul_I_mul, mul_one]

theorem top_mem (h : 1 ≤ Z) : ⊤ ∈ ideals F Z := Automorphic.mem_ideals.2 ⟨top_ne_bot, by simpa⟩

variable (F) in
theorem exists_one : ∃ c : Ideal (𝓞 F) → ℂ, ∀ Z ≥ 1, mass Z c = 1 ∧ ∀ ψ t, poly Z c ψ t = 1 := by
  classical
  refine ⟨fun 𝔫 => if 𝔫 = ⊤ then 1 else 0, fun Z h => ⟨?_, fun ψ t => ?_⟩⟩ <;>
    exact (sum_eq_single_of_mem _ (top_mem h) fun _ _ n => by simp [n]).trans (by simp [← Ideal.one_eq_top])

theorem one_le_mass (h : 1 ≤ Z) : 1 ≤ mass Z A.coeff := by
  refine le_trans ?_ (single_le_sum (fun _ _ => by positivity) (top_mem h))
  rw [Series.coeff, Automorphic.euler_top (by simp [sym₃])]; simp

theorem energy_le (p : 0 < δ) : ∃ C > (0 : ℝ), ∃ M : ℕ, ∀ ψ : Hecke F, ψ.Primitive → ∀ Q : ℝ, ψ.𝔪.absNorm ≤ Q → ∀ T,
    energy A ψ T ≤ C * archSize ψ T ^ M * (1 + blur A (Q ^ (3 / 2 + δ)) ψ T) := by
  obtain ⟨C, c, h⟩ := HasSingle.out A _ (half_pos p)
  obtain ⟨k, b⟩ := A.bound
  obtain ⟨n, l⟩ := exists_nat_gt ((3 / 2 + δ / 2) / (δ / 2))
  have z : (0 : ℝ) < n := lt_trans (by positivity) l
  rw [div_lt_comm₀ (half_pos p) z] at l
  refine ⟨max C (3 ^ (k * 2)), by positivity, (n + 1) * k * 2, fun ψ q Q le T => ?_⟩
  have o := one_le_archSize ψ T
  have := blur_nonneg A (Q ^ (3 / 2 + δ)) ψ T
  have one := (Automorphic.one_le_absNorm ψ.ne_bot).trans le
  obtain u | u := le_total (archSize ψ T ^ n) Q
  · grw [← le_max_left, ← one_le_pow₀ o, mul_one]
    refine h ψ q T _ ?_
    rw [← rpow_natCast, ← le_rpow_inv_iff_of_pos (by positivity) (by positivity) z] at u
    grw [le, u, ← rpow_one_add' (by positivity) (by positivity), ← rpow_mul (by positivity)]
    exact rpow_le_rpow_of_exponent_le one (by linear_combination l)
  grw [← le_max_right, ← this]
  trans ((archSize ψ T ^ n * archSize ψ T * 3) ^ k) ^ 2 * |T + 1 - T|
  swap
  · rw [add_sub_cancel_left, abs_one]; apply le_of_eq; ring
  refine (le_norm_self _).trans (intervalIntegral.norm_integral_le_of_norm_le_const fun t m => ?_)
  rw [Set.uIoc_of_le (by simp)] at m
  have := b _ (primitive_raise T q) (1 / 2 + t * I - T * I) (by simp)
  rw [L_raise A q T (by simp), cond, archSize_raise, raise_𝔪] at this
  simp only [sub_add_cancel] at this
  grw [norm_pow, norm_norm, this, le, u]; gcongr
  simp [abs_of_pos (sub_pos.2 m.1)]; linarith [m.2]

end SteinbergRankThree.Analysis.Second
