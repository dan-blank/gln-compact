import Mathlib
import AnabelianGeometry.Foundations.AutomorphicForms.ProModularity.Shifts
import AnabelianGeometry.Foundations.AutomorphicForms.HilbertModularity.NarrowClassRepresentatives

set_option linter.unusedVariables false

noncomputable section

namespace PadicSections
namespace G
namespace PrimeExponentGaloisCohomology

open Classical Finset NumberField
open RealQuadraticModularity (Fx Qb pu IsFrobeniusAtValuationSubring IsMultiplicativeSystem EigensystemSetClause)
open PadicProModularity (IsEisensteinTraceRep IsProModularOver HasIntegralTraceBounds IsModularOfWeight₂ HasAssociatedEigensystem)
open scoped commutatorElement

variable (l : ℕ) [Fact l.Prime]

def cyc (g : HE.GK ℚ) : ℤ_[l] := (cyclotomicCharacter (HE.Cl ℚ) l g.toRingEquiv : ℤ_[l])

end PrimeExponentGaloisCohomology
end G
end PadicSections
