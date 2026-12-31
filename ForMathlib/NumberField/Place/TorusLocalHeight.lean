import ForMathlib.Elimination.Arithmetic.Height
import ForMathlib.NumberField.Approximation.Strong
import ForMathlib.Compatibility02.LemmasPart03
import ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open IsDedekindDomain Real Function Module

namespace NumberField

variable {k ι : Type*} [Field k] [NumberField k] [Fintype ι]

noncomputable def torusLocalHeight (x : ι → k) (w : Place k) : ℝ := ∑ l, |log (w.abs (x l))|

theorem abs_log_le_torusLocalHeight (x : ι → k) (w : Place k) (l : ι) :
    |log (w.abs (x l))| ≤ torusLocalHeight x w :=
  Finset.single_le_sum (f := fun l ↦ |log (w.abs (x l))|) (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_univ l)

@[fun_prop]
theorem hasFiniteSupport_torusLocalHeight (x : ι → k) : (torusLocalHeight x).HasFiniteSupport := by
  unfold torusLocalHeight
  fun_prop

theorem placeAverage_torusLocalHeight (x : ι → k) :
    placeAverage (torusLocalHeight x) = 2 * ∑ l, absLogHeight₁ (x l) := by
  unfold torusLocalHeight
  rw [placeAverage_sum]
  simp only [placeAverage_abs_log_abs, Finset.mul_sum]

end NumberField
