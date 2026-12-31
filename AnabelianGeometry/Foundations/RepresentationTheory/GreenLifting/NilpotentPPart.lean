import Mathlib
import ForMathlib.Compatibility.MemLp

namespace PadicSections
namespace G
namespace GroupElementPrimePart

section PiPart

variable {ι : Type} [DecidableEq ι] {M : ι → Type} [∀ i, Group (M i)]

def kill (i : ι) : (∀ j, M j) →* (∀ j, M j) where
  toFun x j := if j = i then 1 else x j
  map_one' := by funext j; split_ifs <;> rfl
  map_mul' x y := by
    funext j
    simp only [Pi.mul_apply]
    split_ifs <;> simp

def keep (i : ι) (x : ∀ j, M j) : ∀ j, M j := fun j => if j = i then x j else 1

theorem keep_pow (i : ι) (x : ∀ j, M j) (N : ℕ) (h : x i ^ N = 1) : keep i x ^ N = 1 := by
  funext j
  simp only [Pi.pow_apply, keep, Pi.one_apply]
  split_ifs with hj
  · subst hj; exact h
  · exact one_pow N

end PiPart

end GroupElementPrimePart
end G
end PadicSections
