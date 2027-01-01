import AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.InducedZetaIntegral.TranslateSpan

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ZetaCutoffLimit
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K}
  {Kp : ∀ n, Subgroup (GL (Fin n) K)} {Ts : ∀ n, Set (Mx n K → ℂ)} {n : ℕ}

def TA (A : Matrix (Fin n) (Fin n) K) (x : Mx n K) : Mx n K := of.symm (A * of x)

theorem continuous_TA (A : Matrix (Fin n) (Fin n) K) : Continuous (TA A) := by
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [TA, Matrix.of_symm_apply, Matrix.mul_apply, Matrix.of_apply]
  exact continuous_finset_sum _ fun c _ => continuous_const.mul ((continuous_apply b).comp (continuous_apply c))

theorem TA_inv_TA_cancel (κ : GL (Fin n) K) (x : Mx n K) : TA (κ⁻¹ : GL (Fin n) K).val (TA κ.val x) = x := by
  simp only [TA, Equiv.apply_symm_apply, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]; rfl

theorem TA_TA_inv_cancel (κ : GL (Fin n) K) (x : Mx n K) : TA κ.val (TA (κ⁻¹ : GL (Fin n) K).val x) = x := by
  simp only [TA, Equiv.apply_symm_apply, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]; rfl

def eT (κ : GL (Fin n) K) : Mx n K ≃ᵐ Mx n K where
  toFun := TA κ.val
  invFun := TA (κ⁻¹ : GL (Fin n) K).val
  left_inv := TA_inv_TA_cancel κ
  right_inv := TA_TA_inv_cancel κ
  measurable_toFun := (continuous_TA _).measurable
  measurable_invFun := (continuous_TA _).measurable

theorem int_left (hlin : St_lin) (hL : Lc μ Kp Ts) (κ : GL (Fin n) K) (hdet : ‖κ.val.det‖ = 1) (H : Mx n K → ℂ) :
    ∫ x, H (TA κ.val x) ∂muM μ n n = ∫ x, H x ∂muM μ n n := by
  have hmap := (((hlin K μ Kp Ts hL).2 n n).2.2.1 κ)
  rw [hdet, inv_one, one_pow, ENNReal.ofReal_one, one_smul] at hmap
  have := integral_map_equiv (eT κ) H (μ := muM μ n n)
  rw [show ((eT κ : Mx n K → Mx n K)) = fun x => of.symm (κ.val * of x) from rfl, hmap] at this
  exact this.symm

end

end GeneralLinearForms.GodementJacquet.ZetaCutoffLimit
