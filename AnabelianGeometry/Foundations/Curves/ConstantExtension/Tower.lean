import Mathlib
import AnabelianGeometry.Foundations.Curves.ConstantExtension.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Defs
import AnabelianGeometry.Foundations.Curves.ConstantField.Main

noncomputable section

namespace PadicSections
namespace G

open B ConstantElementsSubfield ConstantsAlgebraicClosure

section
variable (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K]

theorem coe_closureConstantSubfield_eq_algebraicClosure :
    (closureConstantSubfield ka K : Set (AlgebraicClosure K)) = (algebraicClosure ka (AlgebraicClosure K) : Set _) := by
  have := charP_algebraicClosure_ringChar (ka := ka) (K := K)
  apply le_antisymm
  · intro x hx
    rw [← const_eq_algCl]
    exact (Subfield.closure_le.2 (fun y hy => hy) : closureConstantSubfield ka K ≤ cSub ka _) hx
  · intro x hx
    rw [← const_eq_algCl] at hx
    exact Subfield.subset_closure hx

def AlgebraicClosureEquivConstants : (algebraicClosure ka (AlgebraicClosure K)) ≃+* closureConstantSubfield ka K :=
  RingEquiv.subfieldCongr (s := (algebraicClosure ka (AlgebraicClosure K)).toSubfield)
    (SetLike.coe_injective (coe_closureConstantSubfield_eq_algebraicClosure ka K).symm)

theorem isAlgebraic_base_of_isAlgebraic_constants {y : AlgebraicClosure K} (hy : IsAlgebraic (closureConstantSubfield ka K) y) :
    IsAlgebraic ka y := by
  have h2 : IsAlgebraic (algebraicClosure ka (AlgebraicClosure K)) y := by
    have := hy.ringHom_of_comp_eq (S := algebraicClosure ka (AlgebraicClosure K))
      (B := AlgebraicClosure K) (AlgebraicClosureEquivConstants ka K).symm (RingHom.id _)
      (AlgebraicClosureEquivConstants ka K).symm.injective (by ext c; rfl)
    exact this
  exact h2.restrictScalars ka

end

end G
end PadicSections

end
