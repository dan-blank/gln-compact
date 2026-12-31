import GaussianModel.RankTwo.Foundations.Weights.Basic

noncomputable section
namespace RankTwoForms.Weight
open Filter

variable {P : Type*} (w : Weight P) {f g : P → ℝ} {ε : ℝ}

theorem sq_le_mul {r : P → ℝ} (p : ∀ z, 0 ≤ f z) (q : ∀ z, 0 ≤ g z) (h : ∀ z, r z ^ 2 ≤ f z * g z) (a : Bdd f := by fun_prop) (b : Bdd g := by fun_prop) :
    w r ^ 2 ≤ w f * w g := by
  have c : Bdd r := .of_abs_le fun z => Real.abs_le_sqrt (h z)
  have := discrim_le_zero (a := w f) (b := -2 * w r) (c := w g) fun t => by
    have := w.mono fun z => two_mul_le_add_of_sq_le_mul (r := r z * t) (mul_nonneg (p z) (mul_self_nonneg t)) (q z) (by nlinarith [h z, mul_self_nonneg t])
    simp only [map_add, const_mul, mul_const] at this; linarith
  rw [discrim] at this; linarith

theorem cauchy_schwarz (f g : P → ℝ) (a : Bdd f := by fun_prop) (b : Bdd g := by fun_prop) :
    (w fun z => f z * g z) ^ 2 ≤ (w fun z => f z ^ 2) * w fun z => g z ^ 2 :=
  w.sq_le_mul (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) fun _ => (mul_pow ..).le

theorem sq_le_mass_mul (f : P → ℝ) (b : Bdd f := by fun_prop) : w f ^ 2 ≤ w.mass * w fun z => f z ^ 2 := by simpa using w.cauchy_schwarz (fun _ => 1) f

def var (f : P → ℝ) : ℝ := w fun z => (f z - w f) ^ 2

theorem chebyshev (f : P → ℝ) (e : 0 < ε) (b : Bdd f := by fun_prop) : w.prob {z | ε ≤ |f z - w f|} ≤ w.var f / ε ^ 2 :=
  (le_div_iff₀ (by positivity)).2 (w.markov (fun _ => sq_nonneg _) fun _ h => (pow_le_pow_left₀ e.le h 2).trans_eq (sq_abs _))

variable [w.IsMean]

theorem var_eq (f : P → ℝ) : w.var f = (w fun z => f z ^ 2) - w f ^ 2 := by simp [var, sub_sq]; ring

theorem sq_le (f : P → ℝ) (b : Bdd f := by fun_prop) : w f ^ 2 ≤ w fun z => f z ^ 2 := by simpa using w.sq_le_mass_mul f

theorem abs_sub_le_sqrt_var (f : P → ℝ) (b : Bdd f := by fun_prop) : (w fun z => |f z - w f|) ≤ √(w.var f) :=
  Real.le_sqrt_of_sq_le (by simpa only [sq_abs, var] using w.sq_le fun z => |f z - w f|)

variable {φ : ℝ → ℝ} {S : Set ℝ}

end RankTwoForms.Weight
