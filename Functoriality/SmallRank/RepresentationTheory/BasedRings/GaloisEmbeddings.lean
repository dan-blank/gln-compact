import Mathlib
import Functoriality.SmallRank.Statements.SatoTate.Defs
import ForMathlib.Compatibility.ShortNames
import Functoriality.SmallRank.Algebra.LaurentPolynomials.DeepSets
import Functoriality.SmallRank.Statements.SatoTate.Defs
import Functoriality.SmallRank.Algebra.LaurentPolynomials.DeepSets
import Functoriality.SmallRank.RepresentationTheory.BasedRings.IntegerGrading
section
open Filter Equiv Polynomial
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace AlgebraicExtensionEmbeddings
variable {R B : Type} [CommRing R] {D : Dat R B} {n : ℕ}

instance : CharZero (IntLaurentPolynomialRing n) := (ev (0 : T n)).charZero

end AlgebraicExtensionEmbeddings

end SchurFunctorLifts
end
end
