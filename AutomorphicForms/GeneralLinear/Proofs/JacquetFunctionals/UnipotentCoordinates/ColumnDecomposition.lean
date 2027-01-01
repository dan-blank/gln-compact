import AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.UnipotentCoordinates.LongWeylElement

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnipotentColumnDecomposition
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals
open GeneralLinearForms.Proofs₂.LastRowIntegrationFormula (gm_val StrictUpperIndexPair₂ sgF indexSuccEquiv glue glue_s up_cc up_cl up_lc upper_left_embedding_last_last mp_glue bijective_strictUpperIndexPair_succ)

variable {𝕜 : Type} [RCLike 𝕜] {m n : ℕ}

theorem continuous_unipotentMatrix₄ : Continuous fun u : StrictUpperIndexPair₂ n → 𝕜 => (of (nM u) : Matrix (Fin n) (Fin n) 𝕜) := by
  refine continuous_matrix fun a b => ?_
  simp only [of_apply, nM]
  split_ifs
  · exact continuous_const
  · exact continuous_apply _
  · exact continuous_const

theorem inv_val (u : StrictUpperIndexPair₂ n → 𝕜) : (nN u)⁻¹.val = (of (nM u)).adjugate := by
  rw [Matrix.coe_units_inv, nN_val, Matrix.inv_def, det_unipotentMatrix]; simp

def pL (y : StrictUpperIndexPair₂ (m + 1) → 𝕜) : StrictUpperIndexPair₂ m → 𝕜 := fun p => y (sgF (Sum.inl p))
def pR (y : StrictUpperIndexPair₂ (m + 1) → 𝕜) : Fin m → 𝕜 := fun j => y (sgF (Sum.inr j))

theorem glue_p (y : StrictUpperIndexPair₂ (m + 1) → 𝕜) : glue (pL y) (pR y) = y := by
  funext p
  obtain ⟨s, rfl⟩ := bijective_strictUpperIndexPair_succ.2 p
  rw [glue_s]; cases s <;> rfl
theorem pL_glue_eq (u : StrictUpperIndexPair₂ m → 𝕜) (b : Fin m → 𝕜) : pL (glue u b) = u := funext fun p => glue_s u b (Sum.inl p)
theorem pR_glue_eq (u : StrictUpperIndexPair₂ m → 𝕜) (b : Fin m → 𝕜) : pR (glue u b) = b := funext fun p => glue_s u b (Sum.inr p)

theorem glue_cont : Continuous fun p : (StrictUpperIndexPair₂ m → 𝕜) × (Fin m → 𝕜) => glue p.1 p.2 := by
  refine continuous_pi fun q => ?_
  obtain ⟨s, rfl⟩ := bijective_strictUpperIndexPair_succ.2 q
  simp only [glue_s]
  cases s with
  | inl a => exact (continuous_apply a).comp continuous_fst
  | inr a => exact (continuous_apply a).comp continuous_snd

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

def ee (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (m : ℕ) : (StrictUpperIndexPair₂ (m + 1) → 𝕜) ≃ᵐ (Fin m → 𝕜) × (StrictUpperIndexPair₂ m → 𝕜) where
  toFun := fun y => ((nN (pL y))⁻¹.val.mulVec (pR y), pL y)
  invFun := fun p => glue p.2 ((nN p.2).val.mulVec p.1)
  left_inv := fun y => by
    simp only [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec, glue_p]
  right_inv := fun p => by
    simp only [pL_glue_eq, pR_glue_eq, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  measurable_toFun := by
    have hL : Continuous (pL : (StrictUpperIndexPair₂ (m + 1) → 𝕜) → _) := continuous_pi fun p => continuous_apply _
    have hR : Continuous (pR : (StrictUpperIndexPair₂ (m + 1) → 𝕜) → _) := continuous_pi fun p => continuous_apply _
    refine Continuous.measurable ?_
    simp only [inv_val]
    exact ((continuous_unipotentMatrix₄.comp hL).matrix_adjugate.matrix_mulVec hR).prodMk hL
  measurable_invFun := by
    refine Continuous.measurable ?_
    simp only [nN_val]
    exact glue_cont.comp (continuous_snd.prodMk ((continuous_unipotentMatrix₄.comp continuous_snd).matrix_mulVec continuous_fst))

end GeneralLinearForms.Proofs₂.UnipotentColumnDecomposition
