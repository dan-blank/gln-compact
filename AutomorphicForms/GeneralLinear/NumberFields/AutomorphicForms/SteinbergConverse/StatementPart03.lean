import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.StatementPart02
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.NumberFieldSteps
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical ComplexConjugate Pointwise ENNReal NNReal ContDiff

noncomputable section
namespace GeneralLinearForms.Steinberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.AdelicAnalysis (ra)
open GeneralLinearForms.WhittakerRays (act IsUnramifiedCharacterOff)
open GeneralLinearForms.GodementJacquet (hh HasModerateGrowthOfOrder)
open GeneralLinearForms.ConverseTheoremPreliminaries (HasAddCharConductorMaximalIdeal Eqv InJ chi IsTrivialOffPlaces Cong)
open GaussianFoundations GaussianFoundations.Integers LanglandsGroupTheory
variable (k : Type) [Field k] [NumberField k]
def St_converse [AdeleTopologyProperties k] : Prop := ∀ n ≥ 1, ∃ m > n + 1, ∀ D : Data k n, D.Hyp m → LanglandsGroupStatements.IsWeaklyAutomorphic D.sys
def St_places : Prop := ∀ᶠ ℓ : ℕ in atTop, ℓ.Prime → ∃ (L S₀ : Finset (Pl k)) (u₀ u : Pl k) (δ ϖ : (u₀.adicCompletion k)ˣ),
  (∀ v, v ∈ L ↔ (ℓ : 𝓞 k) ∈ v.asIdeal) ∧ L.card ≤ Module.finrank ℚ k ∧ (∀ v ∈ L, IsUnramifiedCharacterOff 1 {v}ᶜ) ∧ L ⊆ S₀ ∧ u₀ ∈ S₀ \ L ∧ u ∈ S₀ \ L ∧ u ≠ u₀ ∧
  IsUnramifiedCharacterOff 1 (S₀ : Set (Pl k)) ∧ HasAddCharConductorMaximalIdeal u₀ δ ∧ Unif u₀ ϖ
end GeneralLinearForms.Steinberg
