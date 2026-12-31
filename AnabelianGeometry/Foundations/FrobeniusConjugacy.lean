import Mathlib
import AnabelianGeometry.Foundations.FieldTheory.RationalFunctionField.ClosureGaloisGroup
import AnabelianGeometry.Foundations.ProfiniteGroups.ClosedRelations.Defs

noncomputable section

namespace PadicSections
namespace G
namespace LevelZeroConjugationFacts

open HE

def AlgebraicConstantsFinite : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [CharP L p] (s : Finset L),
    {x | x ∈ Subfield.closure (s : Set L) ∧ ∃ n : ℕ, 1 ≤ n ∧ x ^ (p ^ n) = x}.Finite

end LevelZeroConjugationFacts
end G
end PadicSections

end
