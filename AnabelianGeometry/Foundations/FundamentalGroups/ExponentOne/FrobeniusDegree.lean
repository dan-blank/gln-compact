import Mathlib
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import AnabelianGeometry.Foundations.ProfiniteGroups.ClosedRelations.Defs

noncomputable section

namespace PadicSections
namespace G

theorem pow_pow_sub_one_eq_one {Y : Type} [Field Y] (p n : ℕ) (hp : 2 ≤ p) (hn : 1 ≤ n) (x : Y)
    (hx0 : x ≠ 0) (hx : x ^ (p ^ n) = x) : x ^ (p ^ n - 1) = 1 := by
  have h1 : 1 ≤ p ^ n := Nat.one_le_pow _ _ (by omega)
  have : x ^ (p ^ n - 1) * x = 1 * x := by
    rw [← pow_succ, Nat.sub_add_cancel h1, hx, one_mul]
  exact mul_right_cancel₀ hx0 this

end G
end PadicSections
