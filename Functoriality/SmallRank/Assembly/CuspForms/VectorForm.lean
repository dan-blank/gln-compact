import Functoriality.SmallRank.AutomorphicForms.Temperedness.CommutingEndomorphismGrowth
import Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.NumberTheoreticLemmas
open NumberField IsDedekindDomain Filter Polynomial Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace RamanujanSelberg
namespace CuspFormVectorClauses
variable {F : Type} [Field F] [NumberField F]
instance instInfinitePl : Infinite (Pl F) := by
  choose v hv hl using fun p : Nat.Primes => have : (Ideal.span {(p : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 p.2).irreducible
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 F) (Ideal.span {(p : ℤ)})
  refine Infinite.of_injective (fun p : Nat.Primes => (⟨v p, (hv p).isPrime, have := hl p
    Ideal.ne_bot_of_liesOver_of_ne_bot (p := Ideal.span {(p : ℤ)}) (by simpa using p.2.ne_zero) _⟩ : Pl F)) fun p q e => ?_
  have e' : v p = v q := congrArg (·.asIdeal) e
  have := (hl p).over.trans (e' ▸ (hl q).over.symm)
  rw [Ideal.span_singleton_eq_span_singleton, Int.associated_iff_natAbs] at this
  exact Subtype.ext (by simpa using this)

end CuspFormVectorClauses
end RamanujanSelberg
