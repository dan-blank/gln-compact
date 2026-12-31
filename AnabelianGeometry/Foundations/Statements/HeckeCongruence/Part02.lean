import Mathlib
import AnabelianGeometry.Foundations.Statements.HeckeCongruence.HeckeRecursion

set_option linter.unusedVariables false

noncomputable section

namespace PadicSections
namespace G
namespace Cv

open Classical NumberField Finset
open scoped nonZeroDivisors
open RealQuadraticModularity (Fx Qb pu IsFrobeniusAtValuationSubring)
open LatticeNeighbourCongruence (RowLattice₃ mv)
open HeckeRecursionCongruence (HasNormPowerBound)
open PadicProModularity (IsPositiveOneModInIdeal)

section
variable {F : Type} [Field F] [NumberField F]
def hp (V : HilbertQuasimodularForms.T F → ℤ) (n : ℝ) (ν : F) : ℂ := ∏ τ : HilbertQuasimodularForms.T F, (((τ ν : ℝ) ^ ((((V τ : ℤ) : ℝ) - n) / 2) : ℝ) : ℂ)
end

end Cv
end G
end PadicSections
