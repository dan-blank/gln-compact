import AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.WhittakerSums.Convergence
import AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Gauges.IdempotentCut
import AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Factorization.AdelicDecomposition
import AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.GluingTwoPlaces.Translation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SecondSeriesSummability
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse

variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

theorem transposeInv_scalar {R : Type} [CommRing R] (t : Rˣ) : transposeInverse₃ (blockScalarDiagonal n t : GL (Fin n) R) = blockScalarDiagonal n t⁻¹ := Units.ext (diagonal_transpose _)

end GeneralLinearForms.Proofs₂.SecondSeriesSummability
