import Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeAutomorphy.InductionStatement
import Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeTori.GlobalStatement
import Functoriality.SmallRank.TraceFormula.GL2BaseChangeSpectral.SelfDualFourierStatement
import Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.MatrixAveraging
import Functoriality.SmallRank.AutomorphicForms.Ramanujan.Statement
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.TotallyComplexBase
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain μV μI inf ad adI lr iT)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
def ForAllTotallyComplexAdmissible (P : ∀ (k : Fld) [NumberField k] [IsTotallyComplex k], Prop) : Prop :=
  ∀ (k : Fld) [NumberField k] [IsTotallyComplex k], SolubleTowers.Adm k → P k
end CyclicBaseChange.E.TotallyComplexBase
