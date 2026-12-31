import ForMathlib.LinearAlgebra.BaseChange.Basic
import ForMathlib.Hermitian.Adele.ProfiniteIntegers
import ForMathlib.Field.Automorphism.Complex
import ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open Complex Module

noncomputable section

section FiniteIndex

open IntermediateField

variable {k : Type*} [Field k] [Algebra k ℂ] (H : Subgroup (ℂ ≃ₐ[k] ℂ)) [H.FiniteIndex]

instance IntermediateField.finiteDimensional_fixedField_of_finiteIndex :
    FiniteDimensional k (fixedField H) :=
  .of_finrank_pos <|
    Nat.pos_of_dvd_of_pos (finrank_fixedPoints_dvd_index H) H.index_ne_zero_of_finite.bot_lt

instance IntermediateField.isGalois_fixedField_of_finiteIndex [H.Normal] :
    IsGalois k (fixedField H) := by
  refine .of_fixedField_eq_bot k _ (eq_bot_iff.2 fun x fixed => ?_)
  obtain ⟨a, ha⟩ := mem_range_algebraMap_of_forall_algEquiv (k := k) (z := x) fun σ =>
    congrArg Subtype.val <| fixed
      ⟨MulSemiringAction.toAlgEquiv k (FixedPoints.subalgebra k ℂ H) (σ : Gal(ℂ/k) ⧸ H), trivial⟩
  exact ⟨a, Subtype.ext ha⟩

end FiniteIndex

end
