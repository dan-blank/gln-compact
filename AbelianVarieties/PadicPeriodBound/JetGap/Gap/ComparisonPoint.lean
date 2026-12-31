import AbelianVarieties.PadicPeriodBound.JetGap.Gap.ShiftsTriangularCounts
import AbelianVarieties.PadicPeriodBound.JetGap.IntegralCoordinates
import AbcConjecture.Foundations.Preliminaries.Filtrations.Finite

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundJetGap.Gap.Crv
open AbcFoundations HCone HeightLimitLattices PeriodBoundGradedLattices
open HeightLimitLattices.Gr FiniteLengthSystem Tower Tower.Sight Classical

set_option backward.isDefEq.respectTransparency false
open PP
variable {A : Arith} {V ω : Type} [Fintype V] [Fintype ω] [DecidableEq ω] {T : ℕ}
abbrev sh (T : ℕ) (v₀ : V) (s : ℚ) := shift T (Pi.single v₀ s)
variable {v₀ : V} {E E' : Matrix ω ω ℚ} {h : ω → ℕ → A.M.F} {k e n : ℕ} {b : ℝ}
end PeriodBoundJetGap.Gap.Crv
