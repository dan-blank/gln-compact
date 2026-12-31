import Mathlib

noncomputable section

open Polynomial

namespace PadicSections
namespace K
namespace ConstantRootsOfUnity

theorem prim (Om : Type) [Field Om] [IsAlgClosed Om] [CharZero Om] (n : ℕ) (hn : 0 < n) :
    ∃ z : Om, IsPrimitiveRoot z n := by
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero (n : Om) := ⟨by exact_mod_cast hn.ne'⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ (Polynomial.degree_cyclotomic_pos n Om hn).ne'
  exact ⟨z, Polynomial.isRoot_cyclotomic_iff.1 hz⟩

end ConstantRootsOfUnity
end K
end PadicSections

end
