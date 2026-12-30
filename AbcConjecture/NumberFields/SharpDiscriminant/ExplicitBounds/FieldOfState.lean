module
public import AbcConjecture.NumberFields.SharpDiscriminant.StateDescent.IntegralClosure
public import AbcConjecture.NumberFields.SharpDiscriminant.ExplicitBounds.DescentBounds

@[expose] public section

noncomputable section
namespace AbcNumberFields.SharpDiscriminant.SharpDiscriminantExplicitBounds
open AbcNumberFields.SharpDiscriminant.Core AbcNumberFields.SharpDiscriminant.StateDescentLemmas Polynomial IntermediateField Module

namespace FieldAboveModelBound

theorem finrank_adjoin_finset_le {K L : Type*} [Field K] [Field L] [Algebra K L] (s : Finset L)
    (hs : ∀ x ∈ s, IsIntegral K x) :
    finrank K (adjoin K (s : Set L)) ≤ ∏ x ∈ s, (minpoly K x).natDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.coe_empty, adjoin_empty, IntermediateField.finrank_bot]; simp
  | insert a s ha ih =>
    rw [Finset.coe_insert, Set.insert_eq, adjoin_union, Finset.prod_insert ha]
    refine (finrank_sup_le _ _).trans (Nat.mul_le_mul (adjoin.finrank (hs a (by simp))).le ?_)
    exact ih fun x hx => hs x (by simp [hx])

end FieldAboveModelBound

open FieldAboveModelBound

end AbcNumberFields.SharpDiscriminant.SharpDiscriminantExplicitBounds
