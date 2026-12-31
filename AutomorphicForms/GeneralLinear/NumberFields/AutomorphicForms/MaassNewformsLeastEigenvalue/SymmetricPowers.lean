import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.MaassNewformsLeastEigenvalue.LaplaceEigenvalue
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.MaassNewformsLeastEigenvalue.WeightSteps
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewformParameters.SymmetricRoots

open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Least
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ClassicalForms GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.Main.Top
open GeneralLinearForms.ClassicalMaassForms (CompletionRealEquiv IsAdelicMaassFunction)
open GeneralLinearForms.ClassicalHecke (HasNebentypusLevel IsLevelFunctionWithCharacter)
open GeneralLinearForms.Newforms (CuspEigenformOfRank Full Level)
open GeneralLinearForms.WhittakerRays (InCuspidalClass)


theorem sign_sum (L : List ArchimedeanWhittaker.CharacterEntry) : (L.map fun x => (-1 : ℂ) ^ x.1).sum = L.length - 2 * (L.countP fun x => Odd x.1 : ℕ) := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rcases Int.even_or_odd x.1 with h | h
    · simp [ih, h.neg_one_zpow, Int.not_odd_iff_even.2 h]; ring
    · simp [ih, h.neg_one_zpow, h]; ring

end GeneralLinearForms.Least
