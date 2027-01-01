import AutomorphicForms.GeneralLinear.EigenvectorFromZeros.SeveralPlaceOperators
import AutomorphicForms.GeneralLinear.ArchimedeanConverse.FiniteFunctionalEquation
import AutomorphicForms.GeneralLinear.ArchimedeanParameters.RamifiedTwist
import AutomorphicForms.GeneralLinear.ArchimedeanConverse.Gluing
import AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.HeckeOperators.WhittakerAction
import AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.WhittakerTwoPlaces.OperatorLinearity
import AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.WhittakerTwoPlaces.TorusValues
import AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.Newforms.UnipotentDecomposition

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeckeOperatorTranslateSum
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.Proofs₂.ShintaniRecursionProof GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds GeneralLinearForms.Proofs₂.WhittakerBasePoint
open GeneralLinearForms.Proofs₂.WhittakerTwoPlaces (pz uniformiserPower_comm localComponent_pw_eq_one_of_ne fold_T uniformiserPower_zero_eq_one)

theorem up_inj {R : Type} [CommRing R] {m n : ℕ} (h : m ≤ n) : Function.Injective (up (R := R) h) := by
  intro g g' e
  have e1 : (1 + inc R n m * (g.val - 1) * (inc R n m)ᵀ : Matrix (Fin n) (Fin n) R) = 1 + inc R n m * (g'.val - 1) * (inc R n m)ᵀ := congrArg Units.val e
  have e2 := add_left_cancel e1
  have e3 := congrArg (fun X => (inc R n m)ᵀ * X * inc R n m) e2
  simp only [Matrix.mul_assoc, inc_mul h, Matrix.mul_one] at e3
  simp only [← Matrix.mul_assoc, inc_mul h, Matrix.one_mul] at e3
  exact Units.ext (sub_left_injective e3)

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem uh_injective : Function.Injective (uh : G k m → G k (m + 1)) := up_inj _

abbrev ex (F : G k m → ℂ) : G k (m + 1) → ℂ := Function.extend uh F 0

end GeneralLinearForms.Proofs₂.HeckeOperatorTranslateSum
