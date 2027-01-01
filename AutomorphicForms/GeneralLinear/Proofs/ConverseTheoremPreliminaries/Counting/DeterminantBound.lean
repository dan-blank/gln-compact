import AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.WhittakerSumBounds
import AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.AdelicGroup.Convergence
import AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Ideles.LogNormFinite
import AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.Preparation.EmbeddingContinuity
import AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Translates.SlabLemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConjugateLatticePointBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem logNormDet_archEmbed (hC : AdelicGLComponentProperties k m) (h : GL (Fin m) (EE k)) :
    lnd (jE h) = Real.log (mixedEmbedding.norm h.val.det) := by
  unfold lnd ln
  have h1 : ∀ v, ‖pv v (GeneralLinearGroup.det (jE h)).val‖ = 1 := fun v => by
    rw [GeneralLinearForms.Proofs₂.VanishingFromTranslateRelation.localComponent_det₄, (hC.jE h).2 v]; simp
  rw [finprod_congr h1, finprod_one, mul_one, GeneralLinearForms.Proofs₂.VanishingFromTranslateRelation.archComponent_det, (hC.jE h).1]

end GeneralLinearForms.Proofs₂.ConjugateLatticePointBound
