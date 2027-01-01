import Mathlib

noncomputable section
namespace Maass.Automorphic.Gap
open Function MeasureTheory
open scoped Real ComplexConjugate

def phase (x : ℝ) : ℂ := Complex.exp ((2 * π * x : ℝ) * .I)

@[simp] theorem norm_phase (x) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
@[fun_prop] theorem continuous_phase : Continuous phase := by unfold phase; fun_prop
theorem conj_phase (x) : conj (phase x) = phase (-x) := by simp [phase, ← Complex.exp_conj, map_ofNat]

theorem phase_eq_one {x} : phase x = 1 ↔ ∃ n : ℤ, x = n := Complex.exp_eq_one_iff.trans <| exists_congr fun n => by
  rw [show (2 * π * x : ℝ) * Complex.I = x * (2 * π * .I) by push_cast; ring, mul_left_inj' Complex.two_pi_I_ne_zero]; norm_cast

@[simp] theorem phase_int (n : ℤ) : phase n = 1 := phase_eq_one.2 ⟨n, rfl⟩

def HasMean (u : ℝ → ℂ) (z : ℂ) : Prop := ∃ (U : ℝ → ℂ) (C : ℝ), ∀ x, ‖U x‖ ≤ C ∧ HasDerivAt U (u x - z) x

variable {u v : ℝ → ℂ} {z w : ℂ} {A B : ℝ}

theorem HasMean.unique : HasMean u z → HasMean u w → z = w := by
  rintro ⟨U, C, a⟩ ⟨V, D, b⟩
  by_contra h
  obtain ⟨x, p, l⟩ := exists_pos_lt_mul (norm_sub_pos_iff.2 h) (2 * C + 2 * D)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x) (fun x _ => (b x).2.sub (a x).2) (by simp)
  replace e : x * ‖z - w‖ = ‖V x - U x - (V 0 - U 0)‖ := by simpa [abs_of_pos p, -intervalIntegral.integral_sub] using congrArg norm e
  linarith [norm_sub_le_of_le (norm_sub_le_of_le (b x).1 (a x).1) (norm_sub_le_of_le (b 0).1 (a 0).1)]

def CoeffLe (u : ℝ → ℂ) (B : ℝ) : Prop := ∀ ξ, ∃ z, ‖z‖ ≤ B ∧ HasMean (fun x => u x * phase (ξ * x)) z

namespace CoeffLe

theorem mono (h : CoeffLe u A) (l : A ≤ B) : CoeffLe u B := fun ξ => (h ξ).imp fun _ k => ⟨k.1.trans l, k.2⟩

theorem sum {ι : Type} [Fintype ι] {u : ι → ℝ → ℂ} {B : ι → ℝ} (h : ∀ i, CoeffLe (u i) (B i)) :
    CoeffLe (fun x => ∑ i, u i x) (∑ i, B i) := fun ξ => by
  choose z l U C b d using fun i => h i ξ
  exact ⟨∑ i, z i, norm_sum_le_of_le _ fun i _ => l i, fun x => ∑ i, U i x, ∑ i, C i, fun x =>
    ⟨norm_sum_le_of_le _ fun i _ => b i x, (HasDerivAt.fun_sum fun i _ => d i x).congr_deriv (by simp [Finset.sum_mul])⟩⟩

theorem mul (h : CoeffLe u B) (w : ℂ) : CoeffLe (w * u ·) (‖w‖ * B) := fun ξ => by
  obtain ⟨z, l, U, C, k⟩ := h ξ
  exact ⟨w * z, norm_mul_le_of_le le_rfl l, (w * U ·), _, fun x =>
    ⟨norm_mul_le_of_le le_rfl (k x).1, ((k x).2.const_mul w).congr_deriv (by ring)⟩⟩

theorem re (h : CoeffLe u B) : CoeffLe (fun x => (u x).re) B := by
  have k : CoeffLe (fun x => conj (u x)) B := fun ξ => by
    obtain ⟨z, l, U, C, k⟩ := h (-ξ)
    exact ⟨conj z, by simpa, fun x => conj (U x), C, fun x => ⟨by simpa using (k x).1, (k x).2.star.congr_deriv (by simp [conj_phase])⟩⟩
  simpa [Complex.add_conj] using (sum (u := ![u, fun x => conj (u x)]) (B := fun _ => B) (Fin.forall_fin_two.2 ⟨h, k⟩)).mul 2⁻¹

end CoeffLe

end Maass.Automorphic.Gap
