import AbelianVarieties.PadicPeriodBound.ConeSystems.IndexEmbeddings
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Partitions.ShiftedSumNorm
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.UniformVariables.Laws
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LawsAtPrimes.TightnessAndFlats

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundConeSystems
open AbcFoundations HCone HeightLimitLattices
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N
variable {b : Base} {ι κ : ExponentialSizeIndexSets b}

variable {A : Arith} {F : Fld} {Λ : Lt b} {Y : Λ.Var}
namespace Cx
variable {n l d : ℕ} {Δ : Seeded n} {D : Datum Δ l d} (c : Cx A D)
instance (F) : CountableInterFilter (c.most F) := by unfold most; infer_instance
variable {c} {p q : ExponentialSizeIndexSets c.b → Prop}
end Cx

end PeriodBoundConeSystems
