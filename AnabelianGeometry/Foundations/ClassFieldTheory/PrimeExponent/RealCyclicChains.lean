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

inductive RealCyclicPrimeChain : Subgroup (HE.GK ℚ) → Subgroup (HE.GK ℚ) → Prop
  | refl (W : Subgroup (HE.GK ℚ)) : RealCyclicPrimeChain W W
  | step {W W' W'' : Subgroup (HE.GK ℚ)} : RealCyclicPrimeChain W W' → W'' ≤ W' → (W''.subgroupOf W').Normal →
      (W''.relIndex W').Prime → TwoAdicTraceWeights.IsOpenContainingConjugations W'' → RealCyclicPrimeChain W W''

variable (l : ℕ) [Fact l.Prime]

def cyc (g : HE.GK ℚ) : ℤ_[l] := (cyclotomicCharacter (HE.Cl ℚ) l g.toRingEquiv : ℤ_[l])

def PI : Prop := ∀ (W : Subgroup (HE.GK ℚ)) (S : Set (ValuationSubring ℚ)) (r : W →* GL (Fin 2) (PadicAlgCl l)),
  IsEisensteinTraceRep l W S r → ∃ (W' : Subgroup (HE.GK ℚ)) (_ : NumberField (Fx W')), RealCyclicPrimeChain W W' ∧ IsProModularOver l W W' r

end PrimeExponentGaloisCohomology
end G
end PadicSections
