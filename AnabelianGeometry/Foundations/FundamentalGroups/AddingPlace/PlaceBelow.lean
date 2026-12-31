import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.DatumAxioms

noncomputable section

namespace PadicSections
namespace G

open B

theorem exists_primitiveRoot_succ_pow_eq {k : Type} [Field k] [IsAlgClosed k] {l : ℕ} (hl : l.Prime)
    (hlk : (l : k) ≠ 0) (a : ℕ) (ζ : k) (hζ : IsPrimitiveRoot ζ (l ^ a)) :
    ∃ y : k, y ^ l = ζ ∧ IsPrimitiveRoot y (l ^ (a + 1)) := by
  haveI : NeZero (l : k) := ⟨hlk⟩
  haveI : Fact l.Prime := ⟨hl⟩
  rcases a with _ | a
  · obtain ⟨y, hy⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k (l ^ 1)
    refine ⟨y, ?_, hy⟩
    have h1 : ζ = 1 := by simpa using hζ
    rw [h1]; simpa using hy.pow_eq_one
  · obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq ζ hl.pos
    refine ⟨y, hy, ?_⟩
    rw [IsPrimitiveRoot.iff_orderOf]
    apply orderOf_eq_prime_pow
    · intro h
      have : ζ ^ l ^ a = 1 := by
        rw [← hy, ← pow_mul, ← pow_succ']; exact h
      have := hζ.pow_eq_one_iff_dvd (l ^ a) |>.1 this
      exact absurd (Nat.le_of_dvd (pow_pos hl.pos _) this)
        (by rw [not_le]; exact Nat.pow_lt_pow_right hl.one_lt (Nat.lt_succ_self a))
    · rw [pow_succ', pow_mul, hy]; exact hζ.pow_eq_one

theorem exists_compatible_primitive_roots {k : Type} [Field k] [IsAlgClosed k] {l : ℕ} (hl : l.Prime)
    (hlk : (l : k) ≠ 0) : ∃ z : ℕ → k, twRoots k l z := by
  let f : (a : ℕ) → {ζ : k // IsPrimitiveRoot ζ (l ^ a)} := fun a =>
    Nat.rec ⟨1, by simpa using IsPrimitiveRoot.one⟩
      (fun a ζ => ⟨Classical.choose (exists_primitiveRoot_succ_pow_eq hl hlk a ζ.1 ζ.2),
        (Classical.choose_spec (exists_primitiveRoot_succ_pow_eq hl hlk a ζ.1 ζ.2)).2⟩) a
  refine ⟨fun a => (f a).1, fun a => ⟨(f a).2, ?_⟩⟩
  exact (Classical.choose_spec (exists_primitiveRoot_succ_pow_eq hl hlk a (f a).1 (f a).2)).1


end G
end PadicSections

end
