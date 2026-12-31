import ForMathlib.Polynomial.Divisibility.Relations
import ForMathlib.Derivation.Unramified
import ForMathlib.Polynomial.Multivariate.Descent
import ForMathlib.Field.Transcendence.Dimension
import ForMathlib.Field.Embedding
import ForMathlib.LinearAlgebra.BaseChange.Basic
import ForMathlib.Compatibility02.Lemmas
later_mathlib

open scoped Polynomial.Bivariate

namespace Polynomial.Bivariate

variable {R : Type*} [CommRing R]

noncomputable def derivX : Derivation R R[X][Y] R[X][Y] :=
  (PolynomialModule.equivPolynomialSelf (R := R[X])).toLinearMap.compDer
    (derivative' (R := R)).mapCoeffs

@[simp] theorem coeff_derivX (G : R[X][Y]) (n : ℕ) :
    (derivX G).coeff n = derivative (G.coeff n) :=
  rfl

end Polynomial.Bivariate
