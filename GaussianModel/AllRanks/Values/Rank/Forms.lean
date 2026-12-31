import GaussianModel.AllRanks.Chain.Linear
import GaussianModel.AllRanks.Chain.GaussianKernel

noncomputable section

namespace Grand.Value.Rank

open Matrix Module ComplexConjugate

variable {n j : ℕ}

theorem rank_q'_le {F F' : BallForms n n} (d : Chain.SmoothedBallAction.IsDual F F') : F.q'.rank ≤ F'.q.rank := by
  have e := mul_eq_one_comm.1 d
  rw [BallForms.block, BallForms.block, fromBlocks_transpose, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj] at e
  obtain ⟨a, -, b, -⟩ := e
  have maps (x) (m : x ∈ F'.qᵀ.mulVecLin.ker) : F'.g.mulVecLin x ∈ F.q'.mulVecLin.ker := by
    simpa only [add_mulVec, ← mulVec_mulVec, show F'.qᵀ *ᵥ x = 0 from m, mulVec_zero, zero_add, zero_mulVec] using! congr($b *ᵥ x)
  have l := LinearMap.finrank_le_finrank_of_injective (f := F'.g.mulVecLin.restrict maps) <| (injective_iff_map_eq_zero _).2 fun x z => Subtype.ext <| by
    simpa only [add_mulVec, ← mulVec_mulVec, show F'.qᵀ *ᵥ x.1 = 0 from x.2, transpose_transpose, show F'.g *ᵥ x.1 = 0 from congrArg Subtype.val z, mulVec_zero,
      zero_add, one_mulVec] using! congr($a *ᵥ x.1).symm
  have r := F'.qᵀ.mulVecLin.finrank_range_add_finrank_ker
  have s := F.q'.mulVecLin.finrank_range_add_finrank_ker
  rw [← rank_transpose F'.q, Matrix.rank, Matrix.rank]; omega

open MatrixOrder in
theorem exists_complex {q : Matrix (Fin j) (Fin j) ℝ} (p : q.PosSemidef) (r : q.rank ≤ 2) : ∃ l : (Fin j → ℝ) →ₗ[ℝ] ℂ, ∀ t, t ⬝ᵥ q *ᵥ t = ‖l t‖ ^ 2 := by
  obtain ⟨B, rfl : q = Bᵀ * B⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 p.nonneg
  let f : _ →ₗ[ℝ] Euc (Fin j) := (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap ∘ₗ B.mulVecLin
  replace r : finrank ℝ f.range ≤ 2 := by rwa [LinearMap.range_comp, LinearEquiv.finrank_map_eq, ← Matrix.rank, ← rank_transpose_mul_self]
  let o := stdOrthonormalBasis ℝ f.range
  let i := (o.toBasis.constr ℝ (Complex.orthonormalBasisOneI ∘ Fin.castLE r)).isometryOfOrthonormal (v := o.toBasis) o.orthonormal <| by
    convert Complex.orthonormalBasisOneI.orthonormal.comp _ (Fin.castLE_injective r) using 1
    exact funext (o.toBasis.constr_basis ℝ _)
  refine ⟨i.toLinearMap ∘ₗ f.rangeRestrict, fun t => ?_⟩
  rw [LinearMap.comp_apply, LinearIsometry.coe_toLinearMap, i.norm_map, ← real_inner_self_eq_norm_sq, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]; rfl

theorem eq_mul_or {u v s : ℂ} (a : ‖u‖ ^ 2 = ‖s‖ ^ 2 * ‖v‖ ^ 2) (b : ‖u + v‖ ^ 2 = ‖s + 1‖ ^ 2 * ‖v‖ ^ 2) : u - s * v = 0 ∨ u - conj s * v = 0 := by
  obtain rfl | z := eq_or_ne v 0
  · simpa using a
  apply_fun Complex.ofReal at a b
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj', map_add, map_one] at a b
  refine mul_eq_zero.1 (mul_right_cancel₀ ((map_ne_zero conj).2 z) ?_)
  linear_combination u * (b - a) - v * a

end Grand.Value.Rank
