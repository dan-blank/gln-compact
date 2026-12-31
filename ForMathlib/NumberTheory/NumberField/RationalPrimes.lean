import ForMathlib.NumberTheory.NumberField.PrimesAbove

noncomputable section
namespace AlgebraicNumberTheory
open NumberField IsDedekindDomain
open Rat.HeightOneSpectrum (primesEquiv)
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

theorem asIdeal_primesEquiv_symm (p : Nat.Primes) :
    ((primesEquiv (R := 𝓞 ℚ)).symm p).asIdeal = Ideal.span {((p : ℕ) : 𝓞 ℚ)} := by
  change ((Ideal.span {((p : ℕ) : ℤ)}).map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).symm) = _
  rw [Ideal.map_span, Set.image_singleton, map_natCast]

theorem absNorm_primesEquiv_symm (p : Nat.Primes) : Ideal.absNorm ((primesEquiv (R := 𝓞 ℚ)).symm p).asIdeal = p := by
  rw [asIdeal_primesEquiv_symm, Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self, pow_one]

theorem natCast_mem_primesEquiv_symm (p : Nat.Primes) : ((p : ℕ) : 𝓞 ℚ) ∈ ((primesEquiv (R := 𝓞 ℚ)).symm p).asIdeal :=
  (asIdeal_primesEquiv_symm p).ge (Ideal.mem_span_singleton_self _)

end AlgebraicNumberTheory
