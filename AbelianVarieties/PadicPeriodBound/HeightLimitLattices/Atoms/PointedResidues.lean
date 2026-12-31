import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Atoms.Statement
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Atoms.NearUniformCarries
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Cones.Basic

open Filter Topology Matrix Fintype NumberField
open scoped NNReal BigOperators
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone
namespace At
open Setup
variable {R Kd : Type} [Fintype R] [DecidableEq R] [Fintype Kd] {S : Setup R Kd} {A : Arith}

instance (i : S.reg.PrimePointIndex) : Fact (i.2.1.1.1).Prime := ⟨i.2.1.1.2⟩
instance (j) : Nonempty (S.Ω j) := ⟨0, fun c => ⟨0, by have := (S.M_ge j c.1).1; have := S.P₀_ge j; nlinarith⟩⟩
variable {Z : Zero A S.reg} {B : Bar Z}
end At
end HeightLimitLattices
