import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Atoms.PointedResidues
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.ValuedLattices.LeastNormPoint

open Filter Topology Matrix Fintype NumberField
open scoped NNReal BigOperators
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone
namespace At
open Setup
variable {R Kd : Type} [Fintype R] [DecidableEq R] [Fintype Kd] {S : Setup R Kd} {A : Arith} {Z : Zero A S.reg} {B : Bar Z}

abbrev ix (i : S.reg.PrimePointIndex) : S.LevelPrimeIndex := ⟨i.1, i.2.1⟩
end At
end HeightLimitLattices
