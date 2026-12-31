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

theorem sub {n : ℤ} {u v : (BinaryFormRing K)[X]} (hu : HasWeight a n u) (hv : HasWeight a n v) :
    HasWeight a n (u - v) := by
  intro i
  rw [coeff_sub, ← mem_iff]
  exact Submodule.sub_mem _ ((mem_iff _ _).2 (hu i)) ((mem_iff _ _).2 (hv i))

end HasWeight

end Weight

end AbcNumberFields.D
