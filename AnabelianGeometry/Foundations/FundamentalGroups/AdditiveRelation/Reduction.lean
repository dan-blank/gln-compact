import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.KummerPullback.Statements

noncomputable section

namespace PadicSections
namespace G

def ZeroOfInfinitelyManyZeros : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ d : HE.Cl K', (∀ g ∈ HE.barPart (K := K') p ⊤, g d = d) →
    {v : ValuationSubring K' | ∃ s : ValuationSubring (HE.Cl K'), s ≠ ⊤ ∧ HE.below s = v ∧
      s.valuation d < 1}.Infinite → d = 0

namespace ScalingByConstants

variable {K : Type} [Field K] {p : ℕ}

theorem iter {x : HE.Cl K} {n : ℕ} (h : x ^ p ^ n = x) : ∀ k : ℕ, x ^ p ^ (n * k) = x
  | 0 => by simp
  | k + 1 => by rw [Nat.mul_succ, pow_add, pow_mul, iter h k, h]

theorem mul_mem {x y : HE.Cl K} (hx : x ∈ HE.kSet (K := K) p) (hy : y ∈ HE.kSet (K := K) p) :
    x * y ∈ HE.kSet (K := K) p := by
  obtain ⟨n, hn, hxn⟩ := hx
  obtain ⟨m, hm, hym⟩ := hy
  refine ⟨n * m, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
  rw [mul_pow, iter hxn m, mul_comm n m, iter hym n]

theorem inv_mem {x : HE.Cl K} (hx : x ∈ HE.kSet (K := K) p) : x⁻¹ ∈ HE.kSet (K := K) p := by
  obtain ⟨n, hn, hxn⟩ := hx
  exact ⟨n, hn, by rw [inv_pow, hxn]⟩

theorem root_mem (hp : p.Prime) [CharP (HE.Cl K) p] {u v : HE.Cl K} (hu : u ∈ HE.kSet (K := K) p)
    {n : ℕ} (hn : 0 < n) (hv : v ^ n = u) : v ∈ HE.kSet (K := K) p := by
  classical
  have : ExpChar (HE.Cl K) p := ExpChar.prime hp
  obtain ⟨m, hm, hum⟩ := hu
  let f : ℕ → (Polynomial.nthRoots n u).toFinset := fun k =>
    ⟨v ^ p ^ (m * k), by
      rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots hn, pow_right_comm, hv, iter hum k]⟩
  have key : ∀ a b : ℕ, a < b → v ^ p ^ (m * a) = v ^ p ^ (m * b) → v ∈ HE.kSet (K := K) p := by
    intro a b hab heq
    refine ⟨m * (b - a), Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
    apply iterateFrobenius_inj (HE.Cl K) p (m * a)
    simp only [iterateFrobenius_def]
    rw [← pow_mul, ← pow_add, ← mul_add, Nat.sub_add_cancel hab.le, heq]
  obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
  have heq' : v ^ p ^ (m * a) = v ^ p ^ (m * b) := by
    simpa [f] using congrArg Subtype.val heq
  rcases lt_or_gt_of_ne hab with h | h
  · exact key a b h heq'
  · exact key b a h heq'.symm

end ScalingByConstants

end G
end PadicSections
