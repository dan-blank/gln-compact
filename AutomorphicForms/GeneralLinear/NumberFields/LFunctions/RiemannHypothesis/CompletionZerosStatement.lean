import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RiemannHypothesis.GrandRiemannHypothesisStatement
import GaussianModel.AllRanks.Statement

namespace GeneralLinearForms.Link
open RamanujanSelberg LanglandsGroupStatements

def JoinLine : Prop := FormsOfAllRanks.Statement.RiemannHypothesis → FormsOfAllRanks.Statement.RankOne → Main.Everywhere ℚ →
  ∀ (K : Type) [Field K] [NumberField K], Main.Everywhere K → C1 ℚ K → Standard K ∧ (Lifts K → Grand K)

end GeneralLinearForms.Link
