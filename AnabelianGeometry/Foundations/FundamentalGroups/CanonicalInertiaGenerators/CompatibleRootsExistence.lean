import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFrobeniusCriterion.IfStatement
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.NumberFieldInstance

noncomputable section

namespace PadicSections
namespace G
namespace CompatiblePrimitiveRootsExistence

variable {F : Type} [Field F] [IsAlgClosed F]

private lemma step (l : ℕ) (hl : l.Prime) (m : ℕ) (x : F) (hx : IsPrimitiveRoot x (l ^ (m + 1))) :
    ∃ z : F, IsPrimitiveRoot z (l ^ (m + 2)) ∧ z ^ l = x := by
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq x hl.pos
  refine ⟨z, ?_, hz⟩
  have h1 : z ^ l ^ (m + 1 + 1) = 1 := by
    rw [pow_succ', pow_mul, hz, hx.pow_eq_one]
  have h2 : ¬ z ^ l ^ (m + 1) = 1 := by
    rw [pow_succ', pow_mul, hz]
    exact hx.pow_ne_one_of_pos_of_lt (pow_pos hl.pos m).ne' (Nat.pow_lt_pow_right hl.one_lt (Nat.lt_succ_self m))
  have ho := orderOf_eq_prime_pow h2 h1
  have := IsPrimitiveRoot.orderOf z
  rw [ho] at this
  exact this

end CompatiblePrimitiveRootsExistence

end G
end PadicSections
