import ForMathlib.CommutativeAlgebra.Affine.Nullstellensatz
import ForMathlib.CommutativeAlgebra.Localization.Specialization
import ForMathlib.Field.Embedding
import ForMathlib.Valuation.Place.Composite
import ForMathlib.Valuation.IntegralClosure.Basic

open IsLocalRing

variable {A K E : Type*} [CommRing A] [Field K] [Field E] [IsAlgClosed E]

theorem Ideal.exists_valuationSubring_lt_one_iff (p : Ideal A) [p.IsPrime]
    (j : A →+* K) (hp : RingHom.ker j ≤ p) :
    ∃ O : ValuationSubring K, ∀ a, j a ∈ O ∧ (O.valuation (j a) < 1 ↔ a ∈ p) := by
  have units (s : p.primeCompl) : IsUnit (j s) := Ne.isUnit fun zero ↦ s.2 (hp zero)
  let f : Localization.AtPrime p →+* K := IsLocalization.lift units
  obtain ⟨O, mem, _⟩ := exists_factor_valuationRing f
  refine ⟨O, fun a ↦ ?_⟩
  rw [← IsLocalization.lift_eq (S := Localization.AtPrime p) units,
    ← IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime p) p]
  exact ⟨mem _,
    (O.valuation_lt_one_iff _).symm.trans (map_mem_nonunits_iff (f.codRestrict _ mem) _)⟩
