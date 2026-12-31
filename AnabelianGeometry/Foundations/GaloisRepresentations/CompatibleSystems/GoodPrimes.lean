import Mathlib
import AnabelianGeometry.Foundations.ClassFieldTheory.PrimeExponent.RealCyclicChains
import AnabelianGeometry.Foundations.Statements.RealQuadraticModularity.LevelGamma1

set_option linter.unusedVariables false

noncomputable section

namespace PadicSections
namespace G
namespace CompatibleSystemConstruction

open Classical NumberField Finset
open scoped commutatorElement
open RealQuadraticModularity (Fx Qb pu IsFrobeniusAtValuationSubring sr)

section
variable {F : Type} [Field F] [NumberField F]
def dm (k : HilbertQuasimodularForms.T F → ℕ) : ℕ := ∏ τ : HilbertQuasimodularForms.T F, (2 * k τ + 1)
end

variable (l : ℕ) [Fact l.Prime]

end CompatibleSystemConstruction
end G
end PadicSections
