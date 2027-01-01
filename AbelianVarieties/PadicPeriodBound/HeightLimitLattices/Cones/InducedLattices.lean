import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Cones.InducedFiniteLevel

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone
universe u v
open FiniteLengthSystem PP Tower Tower.Sight
namespace Gr
variable {A : Arith} {dg : Degree A} {R : Reg}

variable {S : R.tower.Sight}
instance (j) : Nonempty (S.P j) := card_pos_iff.1 (Nat.cast_pos.1 (S.card_pos j))
end Gr
end HeightLimitLattices
