import Mathlib
import AnabelianGeometry.Foundations.FieldTheory.FiniteFields.ClosureAutomorphism

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusFixedRoots₃

open Polynomial Classical

variable {k : Type} [Field k] (p : ℕ) [hp : Fact p.Prime] [CharP k p]

theorem cover (h : PadicSections.V.IsAlgebraicOverFiniteField k) (F : Finset k) : ∃ N, 1 ≤ N ∧ ∀ x ∈ F, x ^ p ^ N = x := by
  induction F using Finset.induction_on with
  | empty => exact ⟨1, le_refl _, by simp⟩
  | insert a F _ ih =>
    obtain ⟨N, hN, hF⟩ := ih
    obtain ⟨n, hn, ha⟩ := LayerFrobenius.exists_pow_prime_pow_eq_self₂ p h a
    refine ⟨N * n, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · rw [mul_comm]; exact RtL_SepOf_Aut.pow_mul_id p ha N
    · exact RtL_SepOf_Aut.pow_mul_id p (hF x hx) n

end FrobeniusFixedRoots₃
end G
end PadicSections
