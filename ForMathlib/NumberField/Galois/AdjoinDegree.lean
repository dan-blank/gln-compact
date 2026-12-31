import ForMathlib.Elimination.DegreeHeightBounds
import ForMathlib.Field.Automorphism.Galois
import ForMathlib.Height.House
import ForMathlib.Polynomial.Norm.Growth

open NumberField Module Polynomial

section Degree

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

namespace IntermediateField

theorem finrank_adjoin_le_pow_ncard {S : Set L} (hS : S.Finite) {n : ℕ}
    (integral : ∀ α ∈ S, IsIntegral F α) (natDegree_le : ∀ α ∈ S, (minpoly F α).natDegree ≤ n) :
    finrank F (adjoin F S) ≤ n ^ S.ncard := by
  have := hS.fintype
  calc finrank F (adjoin F S) = finrank F ↥(⨆ α : S, F⟮(α : L)⟯) := by
        rw [← biSup_adjoin_simple, iSup_subtype']
    _ ≤ ∏ α : S, finrank F F⟮(α : L)⟯ := finrank_iSup_le_prod _
    _ ≤ n ^ S.ncard := by
        rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
        exact Finset.prod_le_pow_card _ _ _ fun α _ ↦
          (adjoin.finrank (integral α α.2)).trans_le (natDegree_le α α.2)

end IntermediateField

end Degree
