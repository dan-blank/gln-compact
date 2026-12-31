import Mathlib
import AnabelianGeometry.Foundations.FieldTheory.CharacterSums.FrobeniusConjugates
import AnabelianGeometry.Foundations.FieldTheory.FrobeniusFixedPointCount.WeightSum

noncomputable section

open Polynomial

namespace PadicSections
namespace G
namespace FrobeniusRootPartitionProof

variable {F : Type} [Field F] [Fintype F]

def mp (x : AlgebraicClosure F) : MonicIrreduciblePoly F :=
  ⟨minpoly F x, minpoly.monic (Algebra.IsIntegral.isIntegral x),
    minpoly.irreducible (Algebra.IsIntegral.isIntegral x)⟩

end FrobeniusRootPartitionProof
end G
end PadicSections
