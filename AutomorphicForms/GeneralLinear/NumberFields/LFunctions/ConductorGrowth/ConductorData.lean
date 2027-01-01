import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AnalyticNewvectors.FinitePlaceNewvectors
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ConductorGrowth.TestVector
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.Basic

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Growth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Main.Top
open GeneralLinearForms.ReductionTheory (NK)
open GeneralLinearForms.ConverseTheoremPreliminaries (IsTrivialOffPlaces nm)
open GeneralLinearForms.WhittakerRays (IsUnramifiedCharacterOff InCuspidalClass act Ofs)
open GeneralLinearForms.GodementJacquet (hh)
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m n : ℕ}
open GeneralLinearForms.LocalLevelBound (IsWhittakerNormalForm IsFixedByLastRowCongruence Ord Row)
open GeneralLinearForms.LocalZetaFunction (HasScalarZetaCoefficients)
open GeneralLinearForms.WhittakerRays (spn)
open GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂ (adelicBlockEmbed_localEmbed comm1)
open GeneralLinearForms.Proofs₂.GammaRecurrenceRelation (localEmbedding_supported_singleton on_mul)
open GeneralLinearForms.ConverseTheoremPreliminaries (Same)
open GeneralLinearForms.ClassicalMaassForms (tw)
open GeneralLinearForms.AdaptedFunctions (AdelicFactorPlace)
open GeneralLinearForms.DeterminantOperators (sS)

omit [AdeleTopologyProperties k] in
theorem logDet_jFin_eq_log_norm (v : Pl k) (x : GL (Fin n) (v.adicCompletion k)) : lnd (finitePlaceEmbedding v x : G k n) = Real.log ‖x.val.det‖ := by
  obtain ⟨a, b, c⟩ := (adelicAnalysis_aux_three_holds k n).jF v x
  have e : ∀ w, pv w (GeneralLinearGroup.det (finitePlaceEmbedding v x : G k n)).val = (gv w (finitePlaceEmbedding v x)).val.det := fun w => RingHom.map_det ..
  rw [lnd, (adelic_analysis_logarithm_statement k).fin _ {v} ((RingHom.map_det ..).trans ((congrArg (·.val.det) a).trans det_one)) fun w hw => by rw [e, c w (by simpa using hw)]; simp,
    Finset.sum_singleton, e, b]

variable (k)
end GeneralLinearForms.Growth
