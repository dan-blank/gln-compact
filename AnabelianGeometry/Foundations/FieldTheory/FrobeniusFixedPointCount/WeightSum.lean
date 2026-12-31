import Mathlib
import AnabelianGeometry.Foundations.FieldTheory.FrobeniusFixedPointCount.Characters
import AnabelianGeometry.Foundations.FieldTheory.CharacterSums.Defs

noncomputable section

namespace PadicSections
namespace G
namespace QuadraticFixedPointSum

open Polynomial

variable {F : Type} [Field F] [Fintype F]

lemma mem_fix (m : ℕ) (hm : 1 ≤ m) (x : AlgebraicClosure F) :
    x ∈ FrobeniusPowFixedRoots F m ↔ x ^ (Fintype.card F ^ m) = x := by
  classical
  have hne : (X ^ Fintype.card F ^ m - X : (AlgebraicClosure F)[X]) ≠ 0 :=
    FiniteField.X_pow_card_pow_sub_X_ne_zero _ (by omega) Fintype.one_lt_card
  unfold FrobeniusPowFixedRoots
  rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def]
  simp [sub_eq_zero]

end QuadraticFixedPointSum
end G
end PadicSections
