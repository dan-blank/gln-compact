import AbelianVarieties.EllipticCurves.IsogenyPointCount
import AbelianVarieties.EllipticCurves.TorsionPoints
import AbelianVarieties.EllipticCurves.LocalPolynomial
import AbelianVarieties.EllipticCurves.MaximalUnramifiedSubfield
import AbelianVarieties.EllipticCurves.ReductionHomomorphism

namespace Map
open WeierstrassCurve Polynomial IsLocalRing Filter Function
open scoped Classical

lemma Tate.ne_zero {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {π : R}
    {V : WeierstrassCurve R} {T c} (h : Tate π V T c) : c ≠ 0 := by
  induction h with
  | mult V n h₃ h₄ h₆ _ _ h =>
    have : n ≠ 0 := by
      rintro rfl
      exact h (by simpa using dvd_Δ h₃ h₄ h₆)
    split_ifs <;> omega
  | change _ _ _ _ _ h => exact h
  | rescale _ _ _ _ _ _ _ _ h => exact h
  | _ => first | omega | split_ifs <;> omega

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {π : R}
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] {V V' : WeierstrassCurve R}

end Map
