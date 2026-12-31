import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroupField.Statements

noncomputable section

namespace PadicSections
namespace G
namespace OpenSubgroupUniqueness

open IntermediateField

def OpenSubgroupFieldIsFunctionField : Prop :=
  ∀ (p : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ H : Subgroup (HE.GK K), IsOpen (H : Set (HE.GK K)) →
    FiniteDimensional K (SeparableFixedFieldOfSubgroup H) ∧ Algebra.IsSeparable K (SeparableFixedFieldOfSubgroup H) ∧ (SeparableFixedFieldOfSubgroup H).fixingSubgroup = H ∧
    ∃ ka' : Subfield (SeparableFixedFieldOfSubgroup H), Finite ka' ∧ B.IsFunField ka' (SeparableFixedFieldOfSubgroup H)

end OpenSubgroupUniqueness
end G
end PadicSections
