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

instance {j} (P : S.Pm j) : Fact P.1.1.Prime := ⟨P.1.2⟩
end Ba
end HeightLimitLattices
