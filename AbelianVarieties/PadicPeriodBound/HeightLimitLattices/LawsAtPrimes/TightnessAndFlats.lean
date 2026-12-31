import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Atoms.Statement

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone
universe u v
namespace Ba
open Setup Reg
variable {R Kd : Type} [Fintype R] [DecidableEq R] [Fintype Kd] {S : Setup R Kd} {A : Arith}

instance (j k) : NeZero (S.M j k) := ⟨by have := (S.M_ge j k).1; have := S.P₀_ge j; intro h; nlinarith⟩
instance (j) : Nonempty (S.Hat j) := ⟨((0, fun _ => 0), 0, 0)⟩

variable (hN : MonomialMatrixLimitStatement)
include hN
end Ba
end HeightLimitLattices
