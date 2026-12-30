import AbcConjecture.NumberFields.CurveHeightBound.FieldStatements
import AbcConjecture.NumberFields.CurveHeightBound.AffineAlgebraStatements

noncomputable section
namespace AbcNumberFields.D
open Polynomial NumberField

section Ring
variable {R : Type} [CommRing R]

def DegBox (A T : ℕ) (u : R[X][X]) : Prop := u.natDegree ≤ A ∧ ∀ i, (u.coeff i).natDegree ≤ T

def coeffAt (P : R[X][X]) (e : ℕ × ℕ) : R := (P.coeff e.1).coeff e.2

end Ring

end AbcNumberFields.D
