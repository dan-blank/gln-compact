import GaussianModel.RankTwo.Foundations.TypicalSequences.Basic

namespace RankTwoForms
open GaussianFoundations Filter MeasureTheory Topology

section
variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {f : X → ℝ} {t ε M : ℝ}

theorem measureReal_lt_le (p : ∀ z, 0 ≤ f z) (int : Integrable f ν) (pos : 0 < t) (h : ∫ z, f z ∂ν ≤ t * ε) : ν.real {z | t < f z} ≤ ε :=
  (measureReal_mono fun _ h => le_of_lt (α := ℝ) h).trans (le_of_mul_le_mul_left ((mul_meas_ge_le_integral_of_nonneg (.of_forall p) int t).trans h) pos)

theorem integral_le_add_mul {s : Set X} (int : Integrable f ν) (m : 0 ≤ M) (a : ∀ z ∉ s, f z ≤ t) (b : ∀ z, f z ≤ t + M) :
    ∫ z, f z ∂ν ≤ t + M * ν.real s := by
  have k := measurableSet_toMeasurable ν s
  have j := (integrable_const (μ := ν) M).indicator k
  refine (integral_mono int ((integrable_const t).add j) fun z => ?_).trans_eq ?_
  · by_cases h : z ∈ toMeasurable ν s
    · simpa [h] using b z
    · simpa [h] using a z fun k => h (subset_toMeasurable _ _ k)
  · rw [integral_add' (integrable_const t) j, integral_indicator_const _ k]; simp [Measure.real, mul_comm]

end

variable {I α : Type*} {P : I → Type*} [∀ i, MeasurableSpace (P i)] {l : Filter I} {μ : ∀ i, Measure (P i)} [∀ i, IsProbabilityMeasure (μ i)]
  {f g : ∀ i, P i → ℝ} {a b M : ℝ}

end RankTwoForms
