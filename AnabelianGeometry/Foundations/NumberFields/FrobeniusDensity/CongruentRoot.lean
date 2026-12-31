import Mathlib
import AnabelianGeometry.Foundations.NumberFields.FrobeniusDensity.FiniteRamification

noncomputable section

namespace PadicSections
namespace G
namespace Nf0Fix

open NumberField Polynomial

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
theorem coeff_mem {P : K[X]} {v : ValuationSubring K}
    (hv : v ∉ ⋃ i ∈ P.support, {v : ValuationSubring K | P.coeff i ∉ v}) (i : ℕ) : P.coeff i ∈ v := by
  by_cases hi : i ∈ P.support
  · by_contra h
    exact hv (Set.mem_biUnion hi h)
  · rw [Polynomial.notMem_support_iff.mp hi]; exact v.zero_mem

omit [NumberField K] in
theorem aeval_mem (w : ValuationSubring (HE.Cl K)) {P : K[X]}
    (hP : HE.below w ∉ ⋃ i ∈ P.support, {v : ValuationSubring K | P.coeff i ∉ v})
    {x : HE.Cl K} (hx : x ∈ w) : aeval x P ∈ w := by
  rw [aeval_eq_sum_range]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact mul_mem (ValuationSubring.mem_comap.mp (coeff_mem hP i)) (pow_mem hx i)

end Nf0Fix
end G
end PadicSections
