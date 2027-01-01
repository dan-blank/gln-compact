import AutomorphicForms.GeneralLinear.ArchimedeanModels.PrincipalSeriesMap
import AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.MellinTransform.Interpolation
import AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.MellinTransform.KernelIntegrability
import AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.HaarMeasure.GroupIntegrability
import AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.SchwartzAndHaar

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetKernelLeibniz
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanWhittakerIntegrals

open GeneralLinearForms.Proofs₂.HaarGroupIntegrability GeneralLinearForms.Proofs₂.MellinTransformFubini

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

instance scG : SecondCountableTopology (GL (Fin n) 𝕜) := by
  have h1 : SecondCountableTopology (Matrix (Fin n) (Fin n) 𝕜) := inferInstanceAs (SecondCountableTopology (Fin n → Fin n → 𝕜))
  have h2 : SecondCountableTopology (Matrix (Fin n) (Fin n) 𝕜)ᵐᵒᵖ := MulOpposite.opHomeomorph.symm.isInducing.secondCountableTopology
  exact Units.isEmbedding_embedProduct.isInducing.secondCountableTopology

instance lcG : LocallyCompactSpace (GL (Fin n) 𝕜) := by
  have : LocallyCompactSpace (Matrix (Fin n) (Fin n) 𝕜) := inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → 𝕜))
  have : T1Space (Matrix (Fin n) (Fin n) 𝕜) := inferInstanceAs (T1Space (Fin n → Fin n → 𝕜))
  exact Units.isClosedEmbedding_embedProduct.locallyCompactSpace

theorem pe (L : Multiset CharacterEntry) : Differentiable ℂ (fun s => (L.map fun x => exp ((s + x.2) ^ 2)).prod) ∧
    ∀ s : ℂ, (L.map fun x => exp ((s + x.2) ^ 2)).prod ≠ 0 := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons a L ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact ⟨(((differentiable_id.add_const _).pow 2).cexp).mul ih.1, fun s => mul_ne_zero (exp_ne_zero _) (ih.2 s)⟩

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] {μ : Measure 𝕜}

end GeneralLinearForms.Proofs₂.GodementJacquetKernelLeibniz
