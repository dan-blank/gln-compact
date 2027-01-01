import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.WeightDecomposition.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.WeightDecomposition.GaloisAction

namespace AbsoluteGrothendieck.LevelTower.Nl
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix
open AbsoluteGrothendieck.LevelTower.Dc
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {X : Ctx p} {A : Arith X}

theorem chi_one_eq_one : chi p 1 = 1 := by simp [chi]

theorem chi_mul_absGalois (a b : padicAbsGaloisGroup p) : chi p (a * b) = chi p a * chi p b := by simp [chi]

theorem chi_absGalois_ne_zero (a : padicAbsGaloisGroup p) : chi p a ≠ 0 := by
  intro h
  have := chi_mul_absGalois a a⁻¹
  rw [mul_inv_cancel, chi_one_eq_one, h, zero_mul] at this
  exact one_ne_zero this

theorem absGalois_smul_chi₂ (u a : padicAbsGaloisGroup p) : u • chi p a = chi p a := padicAbsGalois_smul_algebraMap u _

theorem mod_ab_mul_of_mem (M : L0.Mod X) {v w : X.F} (hv : v ∈ M.V) (hw : w ∈ M.V) : M.ab (v * w) = M.ab v + M.ab w :=
  funext fun i => (Dc.genusZero_isHom_ab_coord M i).2 v hv w hw

theorem mod_ab_one_eq_zero (M : L0.Mod X) : M.ab 1 = 0 := by
  have := mod_ab_mul_of_mem M (one_mem _) (one_mem _)
  rw [mul_one] at this
  exact left_eq_add.1 this

theorem mod_ab_conj_of_mem (M : L0.Mod X) {v w : X.F} (hv : v ∈ M.V) (hw : w ∈ M.V) : M.ab (v * w * v⁻¹) = M.ab w := by
  have h1 := mod_ab_mul_of_mem M hv (inv_mem hv)
  rw [mul_inv_cancel, mod_ab_one_eq_zero] at h1
  rw [mod_ab_mul_of_mem M (mul_mem hv hw) (inv_mem hv), mod_ab_mul_of_mem M hv hw, add_right_comm (M.ab v), ← h1, zero_add]

theorem eq_of_sum_smul_form_ab_eq {M : L0.Mod X} (z : Pt M) (σ : padicAbsGaloisGroup p) (r r' : Fin (M.d + 1) → ℂ_[p])
    (h : ∀ v ∈ M.V, ∑ j, r j * σ • form (z.c j) (M.ab v) = ∑ j, r' j * σ • form (z.c j) (M.ab v)) : r = r' := by
  have := Dc.coeff_eq_zero_of_form_relation₂ z (fun j => σ⁻¹ • (r j - r' j)) fun v hv => by
    have h1 := congrArg (σ⁻¹ • ·) (sub_eq_zero.2 (h v hv))
    simp only [← Finset.sum_sub_distrib, ← sub_mul, padicAbsGalois_smul_sum, padicAbsGalois_smul_mul₂, padicAbsGalois_inv_smul_smul, padicAbsGalois_smul_zero₂] at h1
    exact h1
  funext j
  have h2 := congrArg (σ • ·) (congrFun this j)
  simp only [padicAbsGalois_smul_inv_smul, Pi.zero_apply, padicAbsGalois_smul_zero₂] at h2
  exact sub_eq_zero.1 h2



end
end AbsoluteGrothendieck.LevelTower.Nl
