import AbcConjecture.NumberFields.Effective.Scale.WordStatement
import AbcConjecture.NumberFields.Effective.IntegerVariables.Statement
import AbcConjecture.NumberFields.Effective.ScaleStructure.Statement
import AbcConjecture.NumberFields.Effective.Representatives.Statement
import AbcConjecture.NumberFields.Effective.Fiber.Statement
import AbcConjecture.NumberFields.Effective.FiltrationSteps.Assembly
import AbcConjecture.NumberFields.Effective.SymmetryLemma.Statement
import AbcConjecture.NumberFields.Effective.Exact.StatementStages
import AbcConjecture.NumberFields.Effective.RulesAtOnePrime.LengthStatement

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Scale
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E.Rep AbcNumberFields.E.Exact
open AbcNumberFields.G (Blk BlockVariableName)

structure ScalePrerequisites : Prop where
  var : VarTop
  world : SetupLemmas
  rep : Rep.RepresentativeLaws
  repNum : Rep.RepNum
  fib : Fiber.FiberLemmas
  fibNum : Fiber.FibNum
  steps : Steps.StepsLaws
  spread : Spread.SpreadLaws
  exact : Exact.Out
  words : MachineQ.WordsAdmissible

end AbcNumberFields.E.Scale
