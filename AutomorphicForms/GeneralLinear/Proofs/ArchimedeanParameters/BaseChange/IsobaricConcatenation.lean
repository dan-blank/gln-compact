import AutomorphicForms.GeneralLinear.ArchimedeanParameters.UnitaryWeakLifts
import AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ParameterBaseChange
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ArchimedeanParameters

section fields
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]

theorem ind_eq (b : Sys K) (v : Pl k) (T : Finset (Pl K)) (hT : ∀ w, w ∈ T ↔ w.under (𝓞 k) = v) :
    ind K b v = ∑ w ∈ T, (b w).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 k))) := by
  have : {w : Pl K | w.under (𝓞 k) = v} = ↑T := by ext w; simp [hT]
  unfold ind
  rw [this, finsum_mem_coe_finset]

theorem ev_of {P : Pl k → Prop} (S : Finset (Pl k)) (h : ∀ v ∉ S, P v) : ∀ᶠ v in cofinite, P v := by
  refine S.finite_toSet.subset fun v hv => ?_
  by_contra hn
  exact hv (h v hn)
end fields

end GeneralLinearForms.Proofs₂.ParameterBaseChange
