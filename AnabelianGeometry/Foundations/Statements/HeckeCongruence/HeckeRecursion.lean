import Mathlib
import AnabelianGeometry.Foundations.AutomorphicForms.ProModularity.Shifts
import AnabelianGeometry.Foundations.Statements.RealQuadraticModularity.LatticesAndSeries

set_option linter.unusedVariables false

noncomputable section

namespace PadicSections
namespace G
namespace HeckeRecursionCongruence

open Classical NumberField Finset
open scoped nonZeroDivisors
open LatticeNeighbourCongruence (RowLattice₃ mv L1 L2 A4 A6)
open RealQuadraticModularity (Fx Qb pu IsFrobeniusAtValuationSubring sr)
open PadicProModularity (Mw IsModularCoefficientSeries MatchesFrobeniusData HasShiftsWithPrimesIn IsEisensteinTraceRep HasIntegralTraceBounds IsProModularOver FiniteSystemStatement cy)

section
variable {F : Type} [Field F] [NumberField F]

def HasNormPowerBound (e : ℕ) (x : Ideal (𝓞 F) → ℂ) : Prop := ∀ 𝔫 : Ideal (𝓞 F), 𝔫 ≠ ⊥ → ‖x 𝔫‖ ≤ (Ideal.absNorm 𝔫 : ℝ) ^ e

end

end HeckeRecursionCongruence
end G
end PadicSections
