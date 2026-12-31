import Functoriality.SmallRank.AutomorphicForms.GL2BaseChange.Statement
import Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.IdeleNorm
import Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.OneDimensionalAlgebra
import Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Functoriality.SmallRank.LFunctions.LocalRankinSelberg.QuotientIntegral
import Functoriality.SmallRank.LFunctions.RankinSelbergLocal.UnramifiedFactors
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ContDiff
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector μV inf fin Bd)
section gen
open AdelicSymplecticBasics (Pl)
variable {L : Type} [Field L] [NumberField L]
abbrev V2 (L : Type) [Field L] [NumberField L] := AdelicRowVector L (Fin 2)
end gen
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
end CyclicBaseChange.E
end
end
