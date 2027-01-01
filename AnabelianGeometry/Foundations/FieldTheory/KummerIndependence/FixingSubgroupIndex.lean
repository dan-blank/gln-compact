import Mathlib
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G
namespace SUnitExceptionalSet

open KummerReductionSourceData HE

theorem fix_index_ne_zero {K L : Type*} [Field K] [Field L] [Algebra K L]
    (E : IntermediateField K L) [FiniteDimensional K E] : E.fixingSubgroup.index ≠ 0 := by
  classical
  have hfin : Finite ((L ≃ₐ[K] L) ⧸ E.fixingSubgroup) := by
    let f : (L ≃ₐ[K] L) ⧸ E.fixingSubgroup → (E →ₐ[K] L) := fun q =>
      Quotient.liftOn' q (fun g => ((g : L →ₐ[K] L).comp E.val)) (by
        intro a b hab
        rw [QuotientGroup.leftRel_apply, IntermediateField.mem_fixingSubgroup_iff] at hab
        ext x
        have h := hab x x.2
        simp only [AlgHom.comp_apply, IntermediateField.coe_val, AlgEquiv.coe_toAlgHom]
        rw [AlgEquiv.mul_apply] at h
        have := congrArg a h
        simpa using this.symm)
    refine Finite.of_injective f ?_
    intro q1 q2 hq
    induction q1 using QuotientGroup.induction_on with | H a => ?_
    induction q2 using QuotientGroup.induction_on with | H b => ?_
    rw [QuotientGroup.eq, IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have h := congrArg (fun φ : E →ₐ[K] L => φ ⟨x, hx⟩) hq
    simp only [f, Quotient.liftOn'_mk'', QuotientGroup.mk, AlgHom.comp_apply,
      IntermediateField.coe_val, AlgEquiv.coe_toAlgHom] at h
    rw [AlgEquiv.mul_apply, ← h]
    simp
  exact Subgroup.index_ne_zero_of_finite

end SUnitExceptionalSet
end G
end PadicSections
