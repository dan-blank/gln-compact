import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LawsAtPrimes.TightnessAndFlats

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone
universe u v
namespace Ba
open Setup Reg
variable {R Kd : Type} [Fintype R] [DecidableEq R] [Fintype Kd] {S : Setup R Kd} {A : Arith}
variable {Z : Zero A S.reg} (B : Bar Z)

abbrev ev (S : Setup R Kd) : S.reg.OperatorFamilyAtPrimes := fun j P => evM (S.T j) (ptM (Kbar P))
variable (hu : ∀ j P, IsUnit (ev S j P))
include hu
variable (hN : MonomialMatrixLimitStatement)
include hN
end Ba
end HeightLimitLattices
