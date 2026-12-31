import Functoriality.Icosahedral.TotallyComplexTemperedness
import Functoriality.SmallRank.AutomorphicForms.GL2BaseChange.ReductionStatement
import Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeAutomorphy.DegreeInduction
import Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.StableClassOfFields
import Functoriality.AdmissibleClasses.IteratedClass.Defs
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.TotallyComplexBase.GL2BaseChangeOverClass
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain μV μI inf ad adI lr iT)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
variable (𝒞 : Fld → Prop)
def ForTotallyComplexInClass (P : ∀ (k : Fld) [NumberField k] [IsTotallyComplex k], Prop) : Prop :=
  ∀ (k : Fld) [NumberField k] [IsTotallyComplex k], 𝒞 k → P k
end CyclicBaseChange.E.TotallyComplexBase.GL2BaseChangeOverClass
