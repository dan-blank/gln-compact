import AbelianVarieties.EllipticCurves.ExtensionFieldPoints

namespace Map
open Polynomial IsLocalRing
open scoped Classical
variable {K L Γ : Type*} [Field K] [Field L] [Algebra K L] [LinearOrderedCommGroupWithZero Γ]
  {w : Valuation L Γ} {B : ValuationSubring L} {ϖ : L} {σ : Gal(L/K)} {i : ℕ}

variable (w ϖ) in
def IsUnif : Prop := ϖ ≠ 0 ∧ w ϖ < 1 ∧ ∀ x ≠ 0, ∃ n : ℤ, w x = w ϖ ^ n

variable (hw : ∀ x, x ∈ B ↔ w x ≤ 1)
include hw

variable [FiniteDimensional K L]

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [PerfectField (ResidueField R)] [Algebra R K] [IsFractionRing R K] {π : R} (hπ : Irreducible π)
  (hB : ∀ x : K, algebraMap K L x ∈ B ↔ x ∈ (algebraMap R K).range)
include hB

variable [IsGalois K L]

variable (hϖ : IsUnif w ϖ)
include hϖ

end Map
