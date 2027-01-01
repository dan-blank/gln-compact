import Functoriality.SmallRank.TraceFormula.GL2BaseChangeSpectral.Statement
import Functoriality.SmallRank.LFunctions.LocalRankinSelberg.QuotientIntegral
import Functoriality.SmallRank.LFunctions.RankinSelbergLocal.LocalFunctionalEquation
import Functoriality.SmallRank.LFunctions.LocalRankinSelberg.EpsilonMonomial
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace CyclicBaseChange.E.S.LocalVanishingLemmas
open AutomorphicComparison (GLv Rp)
open AdelicSymplecticBasics (Fv Pl)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {v : Pl K}
instance t2v : T2Space (GLv (Fin n) v) := (SymplecticTransfer.gl_closedEmb (ι := Fin n) (A := Fv K v)).isEmbedding.t2Space
instance r1v : R1Space (GLv (Fin n) v) := T2Space.r1Space
end CyclicBaseChange.E.S.LocalVanishingLemmas
end
end
