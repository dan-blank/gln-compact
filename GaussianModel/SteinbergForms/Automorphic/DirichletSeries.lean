import GaussianModel.Foundations.Hecke.Residues
import GaussianModel.Foundations.Hecke.LFunctions.PrimePowers

noncomputable section
namespace SteinbergForms.Analysis
open Filter Topology Finset LSeries
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_le_log)

variable {x y : ℕ → ℂ} {s : ℂ} {σ τ : ℝ}

@[fun_prop] theorem analytic_eval (P : Polynomial ℂ) : AnalyticAt ℂ (fun s => P.eval s) s := P.differentiable.analyticAt s

open ComplexConjugate Complex

def imaginaryPower (t : ℝ) (n : ℕ) : ℂ := exp (t * I * Real.log n)

@[simp] theorem norm_imaginaryPower (t n) : ‖imaginaryPower t n‖ = 1 := by rw [imaginaryPower, mul_right_comm, ← ofReal_mul, norm_exp_ofReal_mul_I]
end SteinbergForms.Analysis
