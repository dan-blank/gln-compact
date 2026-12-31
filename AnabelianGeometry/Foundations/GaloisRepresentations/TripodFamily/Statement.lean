import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic

namespace PadicSections

open Polynomial in
noncomputable def BinomialProductPolynomial (p a c : ℕ) : Polynomial (ZMod p) :=
  (-1 : Polynomial (ZMod p)) ^ a *
    ∑ j ∈ Finset.range (a + 1), C ((c.choose (a - j) * (p - 1 - c).choose j : ℕ) : ZMod p) * X ^ j

end PadicSections
