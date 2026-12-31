import GaussianModel.SteinbergRankThree.Automorphic.Blocks.Exponential
import GaussianModel.SteinbergRankThree.Automorphic.Blocks.TestFunction

noncomputable section

namespace SteinbergRankThree.Analysis.Blocks

open NumberField Finset MeasureTheory Filter Topology Automorphic
open Complex (I)

variable {F : Type} [Field F] [NumberField F] {S : Finset (Place F)} {Z Q B : ℝ} {q r : Place F → ℕ → ℂ}

theorem term_add (ψ : Hecke F) (t u : ℝ) (𝔫) : term ψ (t + u) 𝔫 = term ψ t 𝔫 * expMulI₂ (u * -Real.log 𝔫.absNorm) := by
  rcases eq_or_ne 𝔫 0 with rfl | z
  · simp only [map_zero, zero_mul]
  have n : (𝔫.absNorm : ℂ) ≠ 0 := mod_cast (absNorm_pos z).ne'
  simp only [term, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, Complex.cpow_def_of_ne_zero n, div_eq_mul_inv, ← Complex.exp_neg, expMulI₂, mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

@[fun_prop] theorem continuous_term (ψ : Hecke F) (𝔫) : Continuous (term ψ · 𝔫) := by
  have e (t) := term_add ψ 0 t 𝔫
  simp only [zero_add] at e
  exact .congr (by fun_prop) fun t => (e t).symm

def summand (q : Place F → ℕ → ℂ) (ψ : Hecke F) (x : Place F × ℕ) (t : ℝ) : ℂ := q x.1 x.2 / x.2 * term ψ t x.1.asIdeal ^ x.2

@[fun_prop] theorem continuous_summand (q) (ψ : Hecke F) (x) : Continuous (summand q ψ x) := continuous_const.mul ((continuous_term ψ _).pow _)
@[fun_prop] theorem continuous_logSum (Z q) (ψ : Hecke F) : Continuous (logSum Z q ψ) := continuous_finsetSum _ fun x _ => continuous_summand q ψ x

def process (Q : ℝ) (q : Place F → ℕ → ℂ) (ψ : Hecke F) (t ξ : ℝ) : ℂ := logSum (Q ^ 2) q ψ (t + ξ / Real.log Q) - logSum (Q ^ 2) q ψ t

@[fun_prop] theorem continuous_process (Q q) (ψ : Hecke F) (t) : Continuous (process Q q ψ t) := by unfold process; fun_prop

variable [HasSieve F] (S)

end SteinbergRankThree.Analysis.Blocks
