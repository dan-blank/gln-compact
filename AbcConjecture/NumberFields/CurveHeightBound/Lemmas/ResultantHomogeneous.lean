import Mathlib
import AbcConjecture.NumberFields.CurveHeightBound.Statement

noncomputable section
namespace AbcNumberFields.D
open Polynomial

section Weight
variable {K : Type} [Field K]

def HasWeight (a : ℕ) (n : ℤ) (u : (BinaryFormRing K)[X]) : Prop :=
  ∀ i : ℕ, (u.coeff i).IsWeightedHomogeneous (fun _ => (1 : ℤ)) (n - a * i)

namespace HasWeight
variable {a : ℕ}

private theorem mem_iff (m : ℤ) (p : BinaryFormRing K) :
    p ∈ MvPolynomial.weightedHomogeneousSubmodule K (fun _ => (1 : ℤ)) m ↔
      p.IsWeightedHomogeneous (fun _ => (1 : ℤ)) m :=
  MvPolynomial.mem_weightedHomogeneousSubmodule K _ m p

theorem mul {n m : ℤ} {u v : (BinaryFormRing K)[X]} (hu : HasWeight a n u) (hv : HasWeight a m v) :
    HasWeight a (n + m) (u * v) := by
  intro k
  rw [coeff_mul, ← mem_iff]
  refine Submodule.sum_mem _ fun x hx => ?_
  have hxk : x.1 + x.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have he : n + m - a * (k : ℤ) = (n - a * (x.1 : ℤ)) + (m - a * (x.2 : ℤ)) := by
    rw [← hxk]; push_cast; ring
  rw [mem_iff, he]
  exact (hu x.1).mul (hv x.2)

theorem sub {n : ℤ} {u v : (BinaryFormRing K)[X]} (hu : HasWeight a n u) (hv : HasWeight a n v) :
    HasWeight a n (u - v) := by
  intro i
  rw [coeff_sub, ← mem_iff]
  exact Submodule.sub_mem _ ((mem_iff _ _).2 (hu i)) ((mem_iff _ _).2 (hv i))

theorem add {n : ℤ} {u v : (BinaryFormRing K)[X]} (hu : HasWeight a n u) (hv : HasWeight a n v) :
    HasWeight a n (u + v) := by
  intro i
  rw [coeff_add, ← mem_iff]
  exact Submodule.add_mem _ ((mem_iff _ _).2 (hu i)) ((mem_iff _ _).2 (hv i))

end HasWeight

end Weight

end AbcNumberFields.D
