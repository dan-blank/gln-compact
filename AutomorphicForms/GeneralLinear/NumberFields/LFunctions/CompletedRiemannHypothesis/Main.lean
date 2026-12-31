import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CompletedRiemannHypothesis.Theorem
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.ExactLifts
import AutomorphicForms.GeneralLinear.NumberFields.Statements.Parts.AllFieldsStatement
import GaussianModel.AllRanks.Main

namespace GeneralLinearForms.Link
open RamanujanSelberg GeneralLinearForms.SatakeSystemBackground LanglandsGroupStatements

theorem whole : Main.Everywhere ℚ → ∀ (K : Type) [Field K] [NumberField K], Main.Unramified K → WeakInduction ℚ K →
    CompletedRiemannHypothesisSystems K ∧ CompletedRiemannHypothesisForms K ∧ (Main.Products K → CompletedRiemannHypothesisPairs K) ∧ (ExactLifts K → CompletedRiemannHypothesisLifts K) :=
  joinWhole FormsOfAllRanks.Main.riemannHypothesis FormsOfAllRanks.Main.rankOne

end GeneralLinearForms.Link
