import Mathlib
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.Defs

universe u

namespace PadicSections
namespace V

open B

def NTorsionAddSubgroup (A : Type u) [AddCommGroup A] (n : ℕ) : AddSubgroup A where
  carrier := {x | n • x = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_setOf_eq] at *
    rw [smul_add, hx, hy, add_zero]
  neg_mem' := by
    intro x hx
    simp only [Set.mem_setOf_eq] at *
    rw [smul_neg, hx, neg_zero]

def TorsionStructureOfCard : Prop := ∀ (A : Type u) [AddCommGroup A] (N r : ℕ), 1 ≤ N →
  (∀ M : ℕ, M ∣ N → Finite (NTorsionAddSubgroup A M) ∧ Nat.card (NTorsionAddSubgroup A M) = M ^ r) →
    Nonempty (NTorsionAddSubgroup A N ≃+ (Fin r → ZMod N))

end V
end PadicSections
