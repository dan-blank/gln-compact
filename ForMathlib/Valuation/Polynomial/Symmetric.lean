import ForMathlib.Projective.Cone.Proportional
import ForMathlib.Valuation.AbsoluteValue.Basic
import ForMathlib.Valuation.Polynomial.Basic
import ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open Finset

open scoped Pointwise

namespace Finset

variable {R : Type*} [CommRing R] {s : Finset R}

end Finset

namespace Valuation

variable {R Γ : Type*} [CommRing R] [LinearOrderedCommGroupWithZero Γ] (v : Valuation R Γ)
  {s : Finset R}

open Polynomial in
theorem exists_pow_le_map_esymm {s : Multiset R} {x : R} (mem : x ∈ s) :
    ∃ j ∈ Icc 1 s.card, v x ^ j ≤ v (s.esymm j) := by
  obtain zero | pos := eq_zero_or_pos (v x)
  · exact ⟨1, mem_Icc.2 ⟨le_rfl, Multiset.card_pos_iff_exists_mem.2 ⟨x, mem⟩⟩, by simp [zero]⟩
  by_contra! lt
  set n := s.card
  let t (i) := (-1) ^ (i + 1) * (s.esymm (i + 1) * x ^ (n - (i + 1)))
  have root : (s.map (X - C ·)).prod.IsRoot x :=
    dvd_iff_isRoot.1 (Multiset.dvd_prod (Multiset.mem_map_of_mem _ mem))
  have vieta : ∑ i ∈ range n, t i = -x ^ n := by
    simpa [s.prod_X_sub_X_eq_sum_esymm, eval_finsetSum, sum_range_succ', add_eq_zero_iff_eq_neg,
      show s.esymm 0 = 1 by simp [Multiset.esymm]]
      using root
  have small (i) (hi : i ∈ range n) : v (t i) < v x ^ n := by
    simpa [t, pow_mul_pow_sub _ (mem_range.1 hi)] using
      mul_lt_mul_of_pos_right (lt (i + 1) (by simpa using hi)) (pow_pos pos (n - (i + 1)))
  simpa [vieta] using v.map_sum_lt (pow_pos pos n).ne' small

end Valuation
