import AbelianVarieties.PadicPeriodBound.GradedLattices.GradedDistanceUltraproducts
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.PeriodBound.JetsAtTorsionPoints
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Cones.Basic

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundGradedLattices
open AbcFoundations HCone HeightLimitLattices
universe u v
open Gr FiniteLengthSystem PP Tower Tower.Sight WF
namespace Ov

variable {A : Arith} {dg : Degree A} {R : Reg} {S : R.tower.Sight}

theorem chain_mem_steps {x : LeveledPartitionParty Name} (hx : x.Plus) (n b) : chn (A.F x) n b ∈ A.steps := by
  unfold chn
  split_ifs
  exacts [A.top_mem_steps, ⟨x, _, hx, rfl⟩, A.bot_mem_steps]
section
variable {G σ μ : Type} [Group G] [Fintype G] [Fintype σ] [Fintype μ] [Nonempty σ] [Nonempty μ]
def kap (π : G →* GG Name) (μ : Type) [Fintype μ] (x : Tm A.toLeveledPartitionPartyModel σ) : A.M.Sub (G × σ × μ) :=
  ioS π (Sub.pi fun _ => x () : A.M.Sub (σ × μ))
variable {π : G →* GG Name}
end
end Ov
end PeriodBoundGradedLattices
