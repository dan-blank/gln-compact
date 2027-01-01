import GaussianModel.Ramanujan.Automorphic.BoundedForms.AlmostEverywhere
import GaussianModel.Ramanujan.Automorphic.BoundedForms.ModerateGrowth
import GaussianModel.Ramanujan.Automorphic.BoundedForms.SquareIntegrable
import GaussianModel.Ramanujan.Automorphic.QuadraticExtension
import GaussianModel.Ramanujan.Automorphic.Spectrum.Existence
import GaussianModel.Ramanujan.Automorphic.Spectrum.Main
import GaussianModel.Ramanujan.Automorphic.Tempered

namespace RamanujanBound.Cusp
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement
variable {n : ℕ}

theorem infinite_places (E : Type) [Field E] [NumberField E] : Infinite (Place E) := by
  refine ⟨fun _ => ?_⟩
  choose below prime m using exists_below (E := E)
  obtain ⟨p, h, new⟩ := Nat.infinite_setOfPred_prime.exists_notMem_finite (Set.finite_range below)
  have := Ideal.isPrime_span_singleton_of_prime (Nat.prime_iff_prime_int.1 h)
  obtain ⟨P, _, o⟩ := (inferInstance : Nonempty ((Ideal.span {(p : ℤ)}).primesOver (𝓞 E)))
  have mem : (p : 𝓞 E) ∈ P := by simpa using o.over.le (Ideal.mem_span_singleton_self _)
  let v : Place E := ⟨P, ‹_›, fun z => h.ne_zero (by simpa [z] using mem)⟩
  exact Ideal.IsPrime.notMem_of_isCoprime_of_mem ((Nat.coprime_primes (prime v) h).2 fun e => new ⟨v, e⟩).cast (m v) mem

end RamanujanBound.Cusp
