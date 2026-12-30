import AbelianVarieties.ThetaFunctions.AlgebraicTheta.Defs
import AbelianVarieties.ThetaFunctions.Chow.Products
import AbelianVarieties.ThetaFunctions.ThetaSeries.ProjectiveMap

namespace ThetaAlgebraization

open Matrix MvPolynomial AnalyticThetaSeries.K
variable {n : Type} [Fintype n] [DecidableEq n] {Ω : Matrix n n ℂ}

omit [Fintype n] [DecidableEq n] in
theorem re_nsmul_rationalVector (m : ℕ) (a : RationalVectorPair n) : re (m • a) = (m : ℝ) • re a := by
  ext i <;> simp [re]

omit [DecidableEq n] in
theorem sym_re_re_eq_sy (a b : RationalVectorPair n) : sym (re a) (re b) = sy a b := by
  simp [sym, sy, re, dotProduct]

omit [DecidableEq n] in
theorem exists_isCompact_add_lattice : ∃ K : Set (V n), IsCompact K ∧ ∀ a, ∃ x ∈ K, ∃ l, a = x + lat l := by
  refine ⟨Metric.closedBall 0 1, isCompact_closedBall _ _, fun a =>
    ⟨(fun i => Int.fract (a.1 i), fun i => Int.fract (a.2 i)), ?_,
      (fun i => ⌊a.1 i⌋, fun i => ⌊a.2 i⌋), by ext i <;> simp [lat]⟩⟩
  have k : ∀ x : ℝ, ‖Int.fract x‖ ≤ 1 := fun x => by
    rw [Real.norm_of_nonneg (Int.fract_nonneg x)]; exact (Int.fract_lt_one x).le
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
  exact ⟨(pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => k _,
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => k _⟩

theorem hvec_per_eq_smul_vec (h : InSiegelHalfSpace₂ Ω) (m : ℕ) (a : V n) :
    hvec m Ω (per Ω a) = (ex (m ^ 2 * (cx a.1 ⬝ᵥ per Ω a)))⁻¹ • AnalyticThetaSeries.K.vec m Ω a := by
  rw [h.vec_eq, smul_smul, inv_mul_cancel₀ (ex_ne_zero₂ _), one_smul]

end ThetaAlgebraization
