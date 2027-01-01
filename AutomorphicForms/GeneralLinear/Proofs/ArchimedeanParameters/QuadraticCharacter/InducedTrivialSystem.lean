import AutomorphicForms.GeneralLinear.ArchimedeanParameters.CMComparison
import AutomorphicForms.GeneralLinear.GammaMultiplicativity.ZariskiDensityLaurent
import AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.BaseChange.IsobaricConcatenation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.QuadraticCharacterExistence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ArchimedeanParameters

open GeneralLinearForms.Proofs₂.ParameterBaseChange (ind_eq ev_of)

theorem nthRoots_one_one : Polynomial.nthRoots 1 (1 : ℂ) = {1} := by
  rw [IsPrimitiveRoot.one.nthRoots_eq (one_pow 1)]; simp

theorem nthRoots_two_one₂ : Polynomial.nthRoots 2 (1 : ℂ) = {1, -1} := by
  rw [(IsPrimitiveRoot.neg_one 0 (by norm_num)).nthRoots_eq (one_pow 2)]
  simp [Multiset.range_succ]
  exact Multiset.pair_comm _ _

section
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]

theorem ind_split (v : Pl k) (h : Split K v) : ind K (SatakeSystemBackground.one : Sys K) v = {1, 1} := by
  obtain ⟨w, w', hne, hf, h1, h1'⟩ := h
  rw [ind_eq _ v {w, w'} (by intro x; simp [hf]), Finset.sum_pair hne, h1, h1']
  simp [SatakeSystemBackground.one, nthRoots_one_one]

theorem ind_inert (v : Pl k) (h : Inert K v) : ind K (SatakeSystemBackground.one : Sys K) v = {1, -1} := by
  obtain ⟨w, hf, h1⟩ := h
  rw [ind_eq _ v {w} (by intro x; simp [hf]), Finset.sum_singleton, h1]
  simp [SatakeSystemBackground.one, nthRoots_two_one₂]
end

end GeneralLinearForms.Proofs₂.QuadraticCharacterExistence
