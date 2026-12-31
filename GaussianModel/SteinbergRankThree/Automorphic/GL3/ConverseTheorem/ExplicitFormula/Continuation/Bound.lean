import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.ExplicitFormula.Formula
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.EulerFactors.LFunctions.SparseMultiplicities

noncomputable section
namespace AutomorphicGLn.Input.Continuation
open Complex Filter Topology Set MeasureTheory GaussianFoundations.Zeros GaussianFoundations.Zeros.LFun

variable {a : ℝ → ℂ} {n : ℝ → ℕ} {d : ℝ} {s z : ℂ}

theorem norm_k2_mono {ξ : ℝ} (hξ : 0 < ξ) (h : z.re ≤ s.re) : ‖k2 s ξ‖ ≤ ‖k2 z ξ‖ := by
  simp only [k2, norm_div, norm_mul, norm_exp]; gcongr _ * Real.exp ?_ / _
  simp; gcongr

variable {b : ℕ → ℂ} {p : ℕ} {δ : ℝ}

theorem summable_powers (hp : p.Prime) (hδ : 0 < δ) (d : ℝ) : Summable fun j : ℕ+ => d * ((p : ℝ) ^ (-δ)) ^ (j : ℕ) :=
  ((summable_geometric_of_lt_one (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg (mod_cast hp.one_lt) (neg_neg_of_pos hδ))).mul_left d).comp_injective PNat.coe_injective

theorem norm_power_le (hp : p.Prime) (hs : δ ≤ s.re) (j : ℕ) : ‖(p : ℂ) ^ (-(j : ℂ) * s)‖ ≤ ((p : ℝ) ^ (-δ)) ^ j := by
  rw [norm_natCast_cpow_of_pos hp.pos, ← Real.rpow_mul_natCast (by positivity)]
  refine Real.rpow_le_rpow_of_exponent_le (mod_cast hp.one_le) ?_
  simp; nlinarith [j.cast_nonneg (α := ℝ)]

theorem norm_term_le (hp : p.Prime) (hb : ∀ j, 0 < j → ‖b j‖ ≤ d) (hs : δ ≤ s.re) (j : ℕ+) :
    ‖b j / (j : ℕ) * (p : ℂ) ^ (-((j : ℕ) : ℂ) * s)‖ ≤ d * ((p : ℝ) ^ (-δ)) ^ (j : ℕ) := by
  refine norm_mul_le_of_le ?_ (norm_power_le hp hs _)
  rw [norm_div, Complex.norm_natCast]
  exact (div_le_self (norm_nonneg _) (by exact_mod_cast j.2)).trans (hb j j.2)

end AutomorphicGLn.Input.Continuation
