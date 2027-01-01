import AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.JacquetShalikaTransform.CellTranslation

open Filter Complex Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetShalikaTransform
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.JacquetFunctionals GeneralLinearForms.Proofs₂.CellParametrisation GeneralLinearForms.Proofs₂.CellBlockDeterminant GeneralLinearForms.Proofs₂.CellBlockCoordinates GeneralLinearForms.Proofs₂.JacquetFunctionalTransitivity

variable {𝕜 : Type} [RCLike 𝕜] {m : ℕ}

open GeneralLinearForms.Proofs₂.LastRowIntegrationFormula in
lemma mul_upperBlock_apply_castSucc (g : GL (Fin (m + 1)) 𝕜) (k : GL (Fin m) 𝕜) (a : Fin (m + 1)) (b : Fin m) :
    (g * up (Nat.le_succ m) k).val a b.castSucc = ∑ c : Fin m, g.val a c.castSucc * k.val c b := by
  rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_castSucc, up_lc, mul_zero, add_zero]
  simp only [up_cc]

open GeneralLinearForms.Proofs₂.LastRowIntegrationFormula in
lemma mul_upperBlock_apply_last (g : GL (Fin (m + 1)) 𝕜) (k : GL (Fin m) 𝕜) (a : Fin (m + 1)) :
    (g * up (Nat.le_succ m) k).val a (Fin.last m) = g.val a (Fin.last m) := by
  rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_castSucc, upper_left_embedding_last_last, mul_one]
  simp only [up_cl, mul_zero, Finset.sum_const_zero, zero_add]

lemma uc_val_apply_castSucc (x : Fin m → 𝕜) (a : Fin (m + 1)) (b : Fin m) : (uc x).val a b.castSucc = (1 : MM 𝕜 m) a b.castSucc := by
  have := mul_uc1 1 x a b
  rwa [one_mul] at this

lemma uc_val_castSucc_last (x : Fin m → 𝕜) (a : Fin m) : (uc x).val a.castSucc (Fin.last m) = x a := by
  have := mul_columnUnipotent_apply_last 1 x a.castSucc
  rw [one_mul] at this
  rw [this]
  simp [Matrix.one_apply, Fin.castSucc_ne_last]

lemma uc_val_last_last (x : Fin m → 𝕜) : (uc x).val (Fin.last m) (Fin.last m) = 1 := by
  have := mul_columnUnipotent_apply_last 1 x (Fin.last m)
  rw [one_mul] at this
  rw [this]
  simp [Matrix.one_apply, (Fin.castSucc_ne_last _).symm]

open GeneralLinearForms.Proofs₂.LastRowIntegrationFormula in
lemma upperBlock_mul_unipotentColumn (h : GL (Fin m) 𝕜) (y : Fin m → 𝕜) : up (Nat.le_succ m) h * uc y = uc (h.val.mulVec y) * up (Nat.le_succ m) h := by
  ext a b
  refine Fin.lastCases ?_ (fun j => ?_) b
  · rw [mul_columnUnipotent_apply_last, mul_upperBlock_apply_last]
    refine Fin.lastCases ?_ (fun i => ?_) a
    · rw [upper_left_embedding_last_last, uc_val_last_last]; simp [up_lc]
    · rw [up_cl, uc_val_castSucc_last]; simp [up_cc, Matrix.mulVec, dotProduct]
  · rw [mul_uc1, mul_upperBlock_apply_castSucc]
    simp only [uc_val_apply_castSucc]
    refine Fin.lastCases ?_ (fun i => ?_) a
    · rw [up_lc]; simp [Matrix.one_apply, (Fin.castSucc_ne_last _).symm]
    · rw [up_cc]; simp [Matrix.one_apply]

end GeneralLinearForms.Proofs₂.JacquetShalikaTransform
