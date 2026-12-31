import AbcConjecture.NumberFields.CurveHeightBound.AffineAlgebraStatements

noncomputable section
namespace AbcNumberFields.D
open Polynomial NumberField

section Ring
variable {R : Type} [CommRing R]

def coeffAt (P : R[X][X]) (e : ℕ × ℕ) : R := (P.coeff e.1).coeff e.2

end Ring

end AbcNumberFields.D
