import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.LevelMatrices.BlockCompatibility
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.WeightDecomposition.Main


namespace AbsoluteGrothendieck.LevelTower.Nl
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix
open AbsoluteGrothendieck.LevelTower.Dc

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem mod_ab_mul_of_mem_atEveryPrime (M : L0.ModAtEveryPrime X) {v w : X.F} (hv : v ∈ M.V) (hw : w ∈ M.V) : M.ab (v * w) = M.ab v + M.ab w :=
  funext fun i => (Dc.genusZero_isHom_ab_coord_atEveryPrime M i).2 v hv w hw

theorem mod_ab_one_eq_zero_atEveryPrime (M : L0.ModAtEveryPrime X) : M.ab 1 = 0 := by
  have := mod_ab_mul_of_mem_atEveryPrime M (one_mem _) (one_mem _)
  rw [mul_one] at this
  exact left_eq_add.1 this

theorem mod_ab_conj_of_mem_atEveryPrime (M : L0.ModAtEveryPrime X) {v w : X.F} (hv : v ∈ M.V) (hw : w ∈ M.V) : M.ab (v * w * v⁻¹) = M.ab w := by
  have h1 := mod_ab_mul_of_mem_atEveryPrime M hv (inv_mem hv)
  rw [mul_inv_cancel, mod_ab_one_eq_zero_atEveryPrime] at h1
  rw [mod_ab_mul_of_mem_atEveryPrime M (mul_mem hv hw) (inv_mem hv), mod_ab_mul_of_mem_atEveryPrime M hv hw, add_right_comm (M.ab v), ← h1, zero_add]

theorem eq_of_sum_smul_form_ab_eq_atEveryPrime {M : L0.ModAtEveryPrime X} (z : PtAtEveryPrime M) (σ : padicAbsGaloisGroup p) (r r' : Fin (M.d + 1) → ℂ_[p])
    (h : ∀ v ∈ M.V, ∑ j, r j * σ • form (z.c j) (M.ab v) = ∑ j, r' j * σ • form (z.c j) (M.ab v)) : r = r' := by
  have := Dc.coeff_eq_zero_of_form_relation₂_atEveryPrime z (fun j => σ⁻¹ • (r j - r' j)) fun v hv => by
    have h1 := congrArg (σ⁻¹ • ·) (sub_eq_zero.2 (h v hv))
    simp only [← Finset.sum_sub_distrib, ← sub_mul, padicAbsGalois_smul_sum, padicAbsGalois_smul_mul₂, padicAbsGalois_inv_smul_smul, padicAbsGalois_smul_zero₂] at h1
    exact h1
  funext j
  have h2 := congrArg (σ • ·) (congrFun this j)
  simp only [padicAbsGalois_smul_inv_smul, Pi.zero_apply, padicAbsGalois_smul_zero₂] at h2
  exact sub_eq_zero.1 h2


end

end AbsoluteGrothendieck.LevelTower.Nl
