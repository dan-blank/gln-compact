import GaussianModel.QuaternionForms.ModularCurves.QSeries.GaussNorm

noncomputable section
namespace QuaternionForms.Modular
open HahnSeries Finset
open scoped NNReal Nat

def binom (h n : ℕ) : Ser →+ Ser := tw fun α => Ring.choose (α * h : ℂ) n

@[simp] theorem binom_zero (h : ℕ) (F : Ser) : binom h 0 F = F := by ext; simp [binom]

theorem coeff_iterate_der (n : ℕ) (F : Ser) (α : ℚ) : (der^[n] F).coeff α = α ^ n * F.coeff α := by
  induction n with
  | zero => simp
  | succ n e => rw [Function.iterate_succ_apply', coeff_der, e]; ring

end QuaternionForms.Modular
