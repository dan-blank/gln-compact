import Mathlib
import AnabelianGeometry.Foundations.Algebra.FrobeniusContraction.Filtration

noncomputable section

namespace PadicSections
namespace G
namespace PsiFa

open Polynomial StableImageTrace

variable {R : Type} [CommRing R] {Y : Finset R}

theorem mul_le (a b : ℕ) : PoleOrderFiltrationStep R Y a * PoleOrderFiltrationStep R Y b ≤ PoleOrderFiltrationStep R Y (a + b) := by
  unfold PoleOrderFiltrationStep
  rw [Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨z, ⟨j, hj, hz⟩, w, ⟨j', hj', hw⟩, rfl⟩
  refine Submodule.subset_span ⟨j + j', by rw [add_mul]; omega, ?_⟩
  show z * w * _ = _
  rw [pow_add, pow_add]
  calc z * w * ((algebraMap R[X] (A0 R Y) (X * ∏ a ∈ Y, (X - C a))) ^ a *
        (algebraMap R[X] (A0 R Y) (X * ∏ a ∈ Y, (X - C a))) ^ b)
      = (z * (algebraMap R[X] (A0 R Y) (X * ∏ a ∈ Y, (X - C a))) ^ a) *
        (w * (algebraMap R[X] (A0 R Y) (X * ∏ a ∈ Y, (X - C a))) ^ b) := by ring
    _ = _ := by rw [hz, hw]

theorem mul_mem {a b : ℕ} {x z : A0 R Y} (hx : x ∈ PoleOrderFiltrationStep R Y a) (hz : z ∈ PoleOrderFiltrationStep R Y b) :
    x * z ∈ PoleOrderFiltrationStep R Y (a + b) :=
  mul_le a b (Submodule.mul_mem_mul hx hz)

theorem y_pow_mem (i : ℕ) : yA R Y ^ i ∈ PoleOrderFiltrationStep R Y i := by
  refine DenominatorFiltration.mem_FN_of_mul_pow_eq_algebraMap i (X ^ i * (X * ∏ a ∈ Y, (X - C a)) ^ i) ?_ _ ?_
  · refine natDegree_mul_le.trans ?_
    have := (natDegree_pow_le (p := (X * ∏ a ∈ Y, (X - C a) : R[X])) (n := i)).trans
      (Nat.mul_le_mul_left i (DenominatorFiltration.natDeg_E (Y := Y)))
    have h3 := natDegree_X_pow_le (R := R) i
    nlinarith
  · simp only [map_mul, map_pow, yA]

end PsiFa
end G
end PadicSections
