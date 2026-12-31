import Mathlib
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import AnabelianGeometry.Foundations.ProfiniteGroups.ClosedRelations.Defs

noncomputable section

namespace PadicSections
namespace G
namespace ConstantSetClosure

variable {K : Type} [Field K] {p : ℕ}

theorem iter {x : HE.Cl K} {n : ℕ} (hx : x ^ (p ^ n) = x) : ∀ t : ℕ, x ^ (p ^ (n * t)) = x
  | 0 => by simp
  | t + 1 => by
    rw [Nat.mul_succ, pow_add, pow_mul, iter hx t, hx]

theorem kSet_mul {x y : HE.Cl K} (hx : x ∈ HE.kSet (K := K) p) (hy : y ∈ HE.kSet (K := K) p) :
    x * y ∈ HE.kSet (K := K) p := by
  obtain ⟨a, ha, hxa⟩ := hx
  obtain ⟨b, hb, hyb⟩ := hy
  refine ⟨a * b, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
  rw [mul_pow, iter hxa b, mul_comm a b, iter hyb a]

theorem kSet_one : (1 : HE.Cl K) ∈ HE.kSet (K := K) p := ⟨1, le_rfl, one_pow _⟩

theorem kSet_pow {x : HE.Cl K} (hx : x ∈ HE.kSet (K := K) p) : ∀ m : ℕ, x ^ m ∈ HE.kSet (K := K) p
  | 0 => by simpa using (kSet_one (K := K) (p := p))
  | m + 1 => by rw [pow_succ]; exact kSet_mul (kSet_pow hx m) hx

end ConstantSetClosure
end G
end PadicSections
