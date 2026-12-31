import ForMathlib.Elimination.Arithmetic.Height

namespace Size

open MvPolynomial Set

variable {R K K' : Type*} [CommRing R] [Field K] [Field K'] {σ : GrowthScale} {s g : ℕ}

theorem map_mem_boundedFractions {R' : Type*} [CommRing R'] {φ : R →+* R'}
    (hφ : Function.Injective φ)
    {S : Set R} {S' : Set R'} (hS : MapsTo φ S S') {a : R} (ha : a ∈ boundedFractions g S) :
    φ a ∈ boundedFractions g S' := by
  obtain ⟨_, hp, q, hq, ne, rfl⟩ := ha
  exact ⟨_, map_mem_smallPolyValues φ hS hp, φ q, map_mem_smallPolyValues φ hS hq,
    (map_ne_zero_iff φ hφ).2 ne,
    (map_mul ..).symm⟩

end Size
