import GaussianModel.RankTwo.Automorphic.Twists.LindelofBound
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.ExplicitFormula.Continuation.Bound
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.ExplicitFormula.Continuation.FourierTransform

noncomputable section
namespace AutomorphicGLn
open Complex Filter Topology Set MeasureTheory ComplexConjugate GaussianFoundations.Zeros.LFun
open Statement (TwistFunctionalEquation phase)

namespace Input.Continuation
variable {φ a : ℝ → ℂ} {b : ℕ → ℂ} {p : ℕ} {d : ℝ} {s : ℂ} {Ξ g : ℂ → ℂ}

theorem hasSum_deriv_loc (hp : p.Prime) (hb : ∀ j, 0 < j → ‖b j‖ ≤ d) (hs : 0 < s.re) :
    HasSum (fun j : ℕ+ => -log p * (b j * (p : ℂ) ^ (-((j : ℕ) : ℂ) * s))) (deriv (loc b p) s) := by
  have h0 : (p : ℂ) ≠ 0 := mod_cast hp.ne_zero
  refine (hasSum_deriv_of_summable_norm (summable_powers hp (half_pos hs) d)
    (fun j => (DifferentiableOn.const_cpow (by fun_prop) (.inl h0)).const_mul _) (isOpen_re (s.re / 2))
    (fun j z hz => norm_term_le hp hb (le_of_lt hz) j) (half_lt_self hs)).congr_fun fun j => ?_
  rw [((((hasDerivAt_id' s).const_mul _).const_cpow (.inl h0)).const_mul _).deriv]
  field_simp

end Input.Continuation

end AutomorphicGLn
