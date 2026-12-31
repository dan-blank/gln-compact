import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Cones.LatticeDefs

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone
universe u v
open FiniteLengthSystem PP
namespace Gr
variable {A : Arith} {G σ : Type} [Group G] [Fintype G] [Fintype σ]

def ioS (π : G →* GG Name) (S : A.M.Sub σ) : A.M.Sub (G × σ) :=
  Arith.perm (Equiv.prodComm σ G) (Sub.pi fun g => (A.act.hom (π g)).app σ S)
variable {π : G →* GG Name}
end Gr
end HeightLimitLattices
