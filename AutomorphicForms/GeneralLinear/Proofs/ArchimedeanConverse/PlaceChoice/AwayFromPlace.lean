import AutomorphicForms.GeneralLinear.ArchimedeanConverse.ReducedGammaFactors
import AutomorphicForms.GeneralLinear.ArchimedeanConverse.DiagonalSigns
import AutomorphicForms.GeneralLinear.ArchimedeanParameters.CMComparison
import AutomorphicForms.GeneralLinear.EigenvectorFromZeros.SeveralPlaceOperators
import AutomorphicForms.GeneralLinear.JacquetShalikaBound.Estimates
import AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.SatakeParameters.Uniqueness

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConverseSetsOfPlaces
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.ArchimedeanRankinSelberg

variable {k : Type} [Field k] [NumberField k]

theorem hecke_mul {n : ℕ} (v : Pl k) (C sh : G k n → ℂ) (hC : ∀ g x, C (g * finitePlaceEmbedding v x) = C g) (t g) :
    hecke v t (fun g => C g * sh g) g = C g * hecke v t sh g := by
  unfold hecke
  simp only [hC]
  rw [← smul_eq_mul, smul_finsum]
  refine finsum_congr fun h => ?_
  rw [smul_finsum]
  rfl

theorem sat_mul {n : ℕ} (v : Pl k) (C sh : G k n → ℂ) (hC : ∀ g x, C (g * finitePlaceEmbedding v x) = C g) (a : Multiset ℂ) (h : Sat v sh a) :
    Sat v (fun g => C g * sh g) a := by
  refine ⟨h.1, fun κ hκ g => by show C _ * sh _ = C g * sh g; rw [hC, h.2.1 κ hκ], fun ϖ hϖ i hi g => ?_⟩
  rw [hecke_mul v C sh hC, h.2.2 ϖ hϖ i hi g]; ring

end GeneralLinearForms.Proofs₂.ConverseSetsOfPlaces
