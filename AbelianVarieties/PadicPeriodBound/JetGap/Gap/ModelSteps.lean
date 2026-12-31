import AbelianVarieties.PadicPeriodBound.JetGap.Gap.Statement
import AbcConjecture.Foundations.JetTheory.Lifts
import AbcConjecture.Foundations.JetTheory.BandCurves

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundJetGap.Gap
open AbcFoundations HCone HeightLimitLattices PeriodBoundGradedLattices
open HeightLimitLattices.Gr FiniteLengthSystem Tower Tower.Sight Classical

variable {A : Arith} {dg : Degree A}
section
open JetTheory
variable {p : ℕ} [Fact p.Prime] [NeZero p]
def sm {W : ResData p} (σ : ℕ → (JetTheory.NameSampleSpace → ZMod p) → W.M.F) {J : ℕ} {ι : Type} [Fintype ι]
    (E : JetTheory.NameSampleSpace → Fin J × ι → ZMod p) : W.M.F := finsetBoxSum Finset.univ fun x : Fin J × ι => σ x.1 fun ω => E ω x
end
def WOn {G : Type} [Fintype G] (I : Finset Name) (S : A.M.Sub G) : Prop := PP.Word (stepsOn LeveledPartitionParty.Plus A.F I) G S
end PeriodBoundJetGap.Gap
