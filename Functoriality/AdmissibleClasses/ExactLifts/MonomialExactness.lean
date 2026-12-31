import Functoriality.AdmissibleClasses.ExactLifts.Statement
open NumberField Filter Polynomial
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AdmissibleClasses.E.MonomialExactness
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction LocalLanglandsCorrespondence
open SolubleTowers.N (wS CharacterSystemRestriction)
variable {k E : Fld} [NumberField k] [NumberField E]
theorem conj_of (h : k ≤ E) {P Q : Ideal Zb} (hP : P.IsMaximal) (hQ : Q.IsMaximal)
    (e : (PolarisedDeformation.pt k Q hQ).v = (PolarisedDeformation.pt k P hP).v) : ∃ t ∈ Gal k, Q = t⁻¹ • P := by
  have := hP.isPrime; have := hQ.isPrime
  have e3 : P.under (𝓞 k) = Q.under (𝓞 k) := (PolarisedDeformation.pt k P hP).ov.trans ((congrArg (·.asIdeal) e).symm.trans (PolarisedDeformation.pt k Q hQ).ov.symm)
  obtain ⟨g, hg, eg⟩ := trans_primes k P Q e3
  exact ⟨g⁻¹, (Gal k).inv_mem hg, by rw [inv_inv]; exact eg⟩
end AdmissibleClasses.E.MonomialExactness
