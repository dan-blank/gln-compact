import AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.BigCell.OppositeCell
import AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.LastRowIntegration.Determinant
import AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.HaarMeasure.UnipotentCoordinates

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetFunctionalTransitivity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanWhittakerIntegrals

variable {𝕜 : Type} [RCLike 𝕜] {m n : ℕ}

theorem permMatrix_mul_apply₈ (π : Equiv.Perm (Fin n)) (g : GL (Fin n) 𝕜) (a b : Fin n) : (pm π * g).val a b = g.val (π a) b := by
  rw [Units.val_mul]; simp [pm, Matrix.mul_apply, Matrix.one_apply]

theorem dlo_val (h : GL (Fin m) 𝕜) (a b : Fin (m + 1)) :
    (dlo h).val (finRotate (m + 1) a) (finRotate (m + 1) b) = (up (Nat.le_succ m) h).val a b := by
  have e : up (Nat.le_succ m) h = sg (m + 1) * dlo h * (sg (m + 1))⁻¹ := by unfold dlo; group
  rw [e]; unfold sg; rw [CellParametrisation.mul_permMatrix_inv_apply₃, permMatrix_mul_apply₈]

theorem lowerBlock_apply_succ_succ (h : GL (Fin m) 𝕜) (i j : Fin m) : (dlo h).val i.succ j.succ = h.val i j := by
  have := dlo_val h i.castSucc j.castSucc
  rwa [finRotate_apply, finRotate_apply, Fin.coeSucc_eq_succ, Fin.coeSucc_eq_succ, LastRowIntegrationFormula.up_cc] at this
theorem dlo_s0 (h : GL (Fin m) 𝕜) (i : Fin m) : (dlo h).val i.succ 0 = 0 := by
  have := dlo_val h i.castSucc (Fin.last m)
  rwa [finRotate_apply, finRotate_apply, Fin.coeSucc_eq_succ, Fin.last_add_one, LastRowIntegrationFormula.up_cl] at this
theorem dlo_00 (h : GL (Fin m) 𝕜) : (dlo h).val 0 0 = 1 := by
  have := dlo_val h (Fin.last m) (Fin.last m)
  rwa [finRotate_apply, Fin.last_add_one, LastRowIntegrationFormula.upper_left_embedding_last_last] at this

theorem md_det_wl_mul_uni_eq_one (y : GL (Fin n) 𝕜) (hy : Uni y) : md (wl n * y).val.det = 1 := by
  rw [Units.val_mul, Matrix.det_mul, CellParametrisation.det_uni y hy, mul_one]
  have : (wl n : GL (Fin n) 𝕜).val = (1 : Matrix (Fin n) (Fin n) 𝕜).submatrix Fin.revPerm id := rfl
  rw [this, Matrix.det_permute, Matrix.det_one, mul_one]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n))) with h | h <;> simp [h, md]

end GeneralLinearForms.Proofs₂.JacquetFunctionalTransitivity
