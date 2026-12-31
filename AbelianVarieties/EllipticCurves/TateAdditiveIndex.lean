import AbelianVarieties.EllipticCurves.TateKodairaType

namespace Map
open WeierstrassCurve Polynomial IsLocalRing
open scoped Classical
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {π : R}
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] {V : WeierstrassCurve R}

lemma isElliptic_of_ne (h : V.Δ ≠ 0) : (V.baseChange K).IsElliptic :=
  ⟨by simpa [baseChange, map_Δ]⟩

variable (hπ : Irreducible π)
include hπ

variable [HenselianLocalRing R]

end Map
