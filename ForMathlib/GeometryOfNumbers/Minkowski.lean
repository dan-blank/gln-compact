import ForMathlib.Group.AbelianIndex
import ForMathlib.LinearAlgebra.Determinant.MaximalDeterminantBasis
import ForMathlib.LinearAlgebra.PositiveForm.Basic
import ForMathlib.LinearAlgebra.SmallEntries.EntryBound

open Finset Module

theorem Int.exists_eq_smul_dotProduct_eq_one {ι : Type*} [Fintype ι] (j : ι) (a : ι → ℤ) :
    ∃ (d : ℤ) (m u : ι → ℤ), a = d • m ∧ m ⬝ᵥ u = 1 := by
  obtain ⟨m, eq, one⟩ := Finset.univ.extract_gcd a ⟨j, by simp⟩
  obtain ⟨u, hu⟩ := Finset.univ.gcd_eq_sum_mul m
  exact ⟨_, m, u, funext (eq · (by simp)), hu.symm.trans one⟩

open Matrix MeasureTheory Submodule in
theorem Matrix.exists_ne_zero_norm_mulVec_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ}
    (ne : A.det ≠ 0) {R : ℝ} (hR : 0 < R) (lt : |A.det| < R ^ Fintype.card ι) :
    ∃ x : ι → ℤ, x ≠ 0 ∧ ‖A *ᵥ (↑) ∘ x‖ < R := by
  obtain ⟨b, b_eq⟩ : ∃ b : Basis ι ℝ (ι → ℝ), ⇑b = A.col :=
    ⟨basisOfLinearIndependentOfCardEqFinrank' _ (linearIndependent_cols_of_det_ne_zero ne)
      (by simp), by simp⟩
  have volume_lt : volume (ZSpan.fundamentalDomain b) * 2 ^ finrank ℝ (ι → ℝ) <
      volume (Metric.ball (0 : ι → ℝ) R) := by
    rw [← A.det_transpose] at lt
    rw [ZSpan.volume_fundamentalDomain, Real.volume_pi_ball _ hR, b_eq,
      ENNReal.lt_ofReal_iff_toReal_lt (by finiteness)]
    simpa [mul_pow, mul_comm (2 ^ _ : ℝ), -det_transpose] using! lt
  have : Countable (span ℤ (.range b)).toAddSubgroup :=
    inferInstanceAs (Countable (span ℤ (.range b)))
  obtain ⟨⟨y, mem⟩, y_ne, small⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    (ZSpan.isAddFundamentalDomain' b volume) (by simp) (convex_ball 0 R) volume_lt
  obtain ⟨x, rfl⟩ : ∃ x : ι → ℤ, A *ᵥ (↑) ∘ x = y := by
    simpa [mem_span_range_iff_exists_fun, b_eq, funext_iff, mulVec, dotProduct, mul_comm] using mem
  exact ⟨x, fun zero ↦ y_ne (by simp [zero]), mem_ball_zero_iff.1 small⟩

namespace Matrix

open Submodule

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} {R : ℝ}

open Topology in
open scoped MatrixOrder in
theorem PosSemidef.pow_le_det (hA : A.PosSemidef) (hR : 0 < R)
    (long : ∀ x : ι → ℤ, x ≠ 0 → Fintype.card ι * R ≤ (↑) ∘ x ⬝ᵥ A *ᵥ (↑) ∘ x) :
    R ^ Fintype.card ι ≤ A.det := by
  by_contra! lt
  have near : ∀ᶠ ε in 𝓝 (0 : ℝ), (A + ε • 1).det < R ^ Fintype.card ι :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa)
  obtain ⟨ε, ε_pos, lt⟩ := near.exists_gt
  have scalar : (ε • 1 : Matrix ι ι ℝ).PosDef := .smul .one ε_pos
  have posDef : (A + ε • 1).PosDef := .posSemidef_add hA scalar
  obtain ⟨M, hM : A + ε • 1 = Mᵀ * M⟩ :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.1 posDef.posSemidef.nonneg
  have det_lt : |M.det| < √R ^ Fintype.card ι :=
    abs_lt_of_sq_lt_sq (by simpa [hM, ← sq, pow_right_comm _ _ 2, hR.le] using lt) (by positivity)
  obtain ⟨x, ne, small⟩ : ∃ x : ι → ℤ, x ≠ 0 ∧ ‖M *ᵥ (↑) ∘ x‖ < √R :=
    exists_ne_zero_norm_mulVec_lt (by simpa [hM] using posDef.det_pos.ne') (by positivity) det_lt
  set y := M *ᵥ (↑) ∘ x
  have entry (i) : |y i| ≤ √R := (norm_le_pi_norm y i).trans small.le
  refine (long x ne).not_gt ?_
  calc _ < (↑) ∘ x ⬝ᵥ (A + ε • 1) *ᵥ (↑) ∘ x := by
        simpa [add_mulVec] using scalar.dotProduct_mulVec_pos (x := (↑) ∘ x)
          (by simpa [funext_iff] using ne)
    _ = y ⬝ᵥ y := by rw [hM, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    _ ≤ _ := by simpa [hR.le] using le_of_abs_le (abs_dotProduct_le_card_mul entry entry)

theorem PosDef.exists_dotProduct_eq_one_inv_lt [Nonempty ι] (hA : A.PosDef) (hR : 0 < R)
    (long : ∀ x : ι → ℤ, x ≠ 0 → Fintype.card ι * (2 * R) ≤ (↑) ∘ x ⬝ᵥ A *ᵥ (↑) ∘ x) :
    ∃ x u : ι → ℤ, x ⬝ᵥ u = 1 ∧ (↑) ∘ x ⬝ᵥ A⁻¹ *ᵥ (↑) ∘ x < Fintype.card ι * R⁻¹ := by
  have inverse := hA.inv.posSemidef
  obtain ⟨y, ne, short⟩ :
      ∃ y : ι → ℤ, y ≠ 0 ∧ (↑) ∘ y ⬝ᵥ A⁻¹ *ᵥ (↑) ∘ y < Fintype.card ι * R⁻¹ := by
    by_contra! inverse_long
    refine (inverse.pow_le_det (by positivity) inverse_long).not_gt ?_
    calc A⁻¹.det = A.det⁻¹ := by simp
      _ ≤ (2 * R)⁻¹ ^ Fintype.card ι := by
        grw [← hA.posSemidef.pow_le_det (by positivity) long, inv_pow]
      _ < R⁻¹ ^ Fintype.card ι := by
        gcongr
        simp [hR]
  obtain ⟨d, x, u, rfl, one⟩ := Int.exists_eq_smul_dotProduct_eq_one (Classical.arbitrary ι) y
  have one_le : (1 : ℝ) ≤ d * d :=
    mod_cast Int.add_one_le_of_lt (mul_self_pos.2 (left_ne_zero_of_smul ne))
  have cast_eq : ((↑) ∘ (d • x) : ι → ℝ) = (d : ℝ) • (↑) ∘ x := funext (by simp)
  refine ⟨x, u, one, short.trans_le' ?_⟩
  simpa [cast_eq, mulVec_smul, mul_assoc, -zsmul_eq_mul] using
    le_mul_of_one_le_left (inverse.dotProduct_mulVec_nonneg ((↑) ∘ x)) one_le

end Matrix
