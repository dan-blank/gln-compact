import ForMathlib.Operators.QuantumControl.LieAlgebra.Defs
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

open scoped RealInnerProductSpace

namespace Science.CompactGroups

attribute [local instance 100] LieRing.ofAssociativeRing in
def lieAlgebra {G n : Type*} [Group G] [Fintype n] [DecidableEq n] (σ : G →* Matrix n n ℝ) (H : Subgroup G) :
    LieSubalgebra ℝ (Matrix n n ℝ) :=
  .lieSpan ℝ _ (QuantumControl.lieAlgebraOf (H.toSubmonoid.map σ))

variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]

end Science.CompactGroups
