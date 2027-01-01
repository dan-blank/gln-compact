import AbelianVarieties.PadicPeriodBound.JetGap.Ground
import AbelianVarieties.PadicPeriodBound.JetGap.DeRhamLine
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LimitInequality.Operators
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.UniformVariables.LimitCalculus
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LevelData.GaloisAction
import AbcConjecture.Foundations.JetTheory.Lifts.PrimeCounting.PrimesInInterval
import AbelianVarieties.PadicPeriodBound.JetGap.TateLine
import AbcConjecture.Foundations.JetTheory.Jets
import AbcConjecture.Foundations.JetTheory.Lifts.Variables
import AbcConjecture.Foundations.JetTheory.Lifts.WindowTowers
import AbcConjecture.Foundations.JetTheory.Lifts.RationalCurve
import AbcConjecture.Foundations.JetTheory.Lifts.LocalPeriodicity.Periodicity
import AbcConjecture.Foundations.JetTheory.Lifts.LocalPeriodicity.MeetProjection
import AbcConjecture.Foundations.JetTheory.Lifts.LocalPeriodicity.CombinedBounds
import AbcConjecture.Foundations.JetTheory.Lifts.Induction.Periodicity
import AbcConjecture.Foundations.JetTheory.Lifts.Doubling
import AbcConjecture.Foundations.JetTheory.BandCurves

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundJetGap.Gap
open AbcFoundations HCone HeightLimitLattices PeriodBoundGradedLattices
open HeightLimitLattices.Gr FiniteLengthSystem Tower Tower.Sight Classical

variable {A : Arith} {dg : Degree A}
def WOn {G : Type} [Fintype G] (I : Finset Name) (S : A.M.Sub G) : Prop := PP.Word (stepsOn LeveledPartitionParty.Plus A.F I) G S
end PeriodBoundJetGap.Gap
