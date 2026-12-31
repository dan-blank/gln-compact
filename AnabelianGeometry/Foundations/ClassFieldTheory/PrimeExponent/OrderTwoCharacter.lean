import Mathlib
import AnabelianGeometry.Foundations.ClassFieldTheory.PrimeExponent.EvenCharacters
import AnabelianGeometry.Foundations.ClassFieldTheory.PrimeExponent.SumOfInvariants
import AnabelianGeometry.Foundations.ClassFieldTheory.PrimeExponent.VariablePrime

set_option linter.unusedVariables false

noncomputable section

namespace PadicSections
namespace G
namespace PrimeExponentGaloisCohomology

open Classical Finset NumberField
open RealQuadraticModularity (Fx Qb pu IsFrobeniusAtValuationSubring EigensystemSetClause)
open scoped commutatorElement

variable (l : ℕ) [Fact l.Prime]

def kE (E : IntermediateField ℚ_[l] (PadicAlgCl l)) : ℤ_[l] →+* E := (algebraMap ℚ_[l] E).comp PadicInt.Coe.ringHom

def HasEisensteinTraceCongruence {W : Subgroup (HE.GK ℚ)} {E : IntermediateField ℚ_[l] (PadicAlgCl l)} (r : W →* GL (Fin 2) E) : Prop :=
  FiniteDimensional ℚ_[l] E ∧ Continuous r ∧ ∀ g : W, ‖(((r g).1.trace : E) : PadicAlgCl l) - (1 + PadicProModularity.cy l g.1)‖ < 1

def S0 : Prop := l ≠ 2 → ∀ (W : Subgroup (HE.GK ℚ)) (S : Set (ValuationSubring ℚ)) (r : W →* GL (Fin 2) (PadicAlgCl l)), PadicProModularity.IsEisensteinTraceRep l W S r →
  ∃ (W' : Subgroup (HE.GK ℚ)) (h : W' ≤ W) (_ : NumberField (Fx W')) (c : W') (T : Finset (Ideal (𝓞 (Fx W')))) (E : IntermediateField ℚ_[l] (PadicAlgCl l))
    (r' : W' →* GL (Fin 2) E), RealCyclicPrimeChain W W' ∧ Q2 l W' c ∧ AreMaximalAwayFromPrime l W' T ∧ Even (Module.finrank ℚ (Fx W')) ∧ Even #T ∧
    (∀ u : Pf, ¬ IsPlaceAwayFromPrime l u.1 ∨ pu W' u.1 ∈ T → CyclotomicTrivialOnDecomposition l W' u) ∧ HasEisensteinTraceCongruence l r' ∧ Lc l W' (kE l E) T r' ∧ ∀ g : W',
      ∃ s, PadicProModularity.IsSqrtNearOne l s ((r (Subgroup.inclusion h g)).1.det / PadicProModularity.cy l g.1) ∧
        (((r' g).1.trace : E) : PadicAlgCl l) * s = (r (Subgroup.inclusion h g)).1.trace

end PrimeExponentGaloisCohomology
end G
end PadicSections
