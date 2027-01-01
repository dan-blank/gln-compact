import GaussianModel.MaassForms.TwoLegs.Square.InducedIdeleClasses

noncomputable section
namespace Maass.Legs.Square
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Filter Topology MeasureTheory
open GaussianFoundations.Ideles (Place pnorm primeClass flow toFlow)
open scoped ENNReal Pointwise

theorem measure_difference_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {B : ℕ → Set X} {η : ℝ≥0∞} (h : ∀ j, μ (B j) ≤ η) :
    μ {v | ∃ d, ∀ j, v ∈ B j ∨ v ∈ B (d + j)} ≤ 4 * η := by
  rw [Set.ofPred_exists, measure_iUnion_eq_iSup_accumulate]
  refine iSup_le fun n => ?_
  let f j := (toMeasurable μ (B j)).indicator (1 : X → ℝ≥0∞)
  have m j : Measurable (f j) := measurable_one.indicator (measurableSet_toMeasurable ..)
  have one {j v} (k : v ∈ B j) : f j v = 1 := Set.indicator_of_mem (subset_toMeasurable _ _ k) _
  have := mul_meas_ge_le_lintegral (μ := μ) (f := fun v => 2 * ∑ j ∈ .range (2 * (n + 1)), f j v) (by fun_prop) (n + 1 : ℕ)
  rw [lintegral_const_mul _ (by fun_prop), lintegral_finsetSum _ fun j _ => m j] at this
  refine (ENNReal.mul_le_mul_iff_right (a := (n + 1 : ℕ)) (by simp) (by simp)).1 (le_trans ?_ (this.trans ?_))
  · refine mul_le_mul' le_rfl (measure_mono fun v k => ?_)
    obtain ⟨d, l, k⟩ := Set.mem_accumulate.1 k
    have := Finset.card_nsmul_le_sum (.range (n + 1)) (fun j => f j v + f (d + j) v) 1 fun j _ => by obtain k | k := k j <;> simp [one k]
    rw [Finset.card_range, nsmul_one, Finset.sum_add_distrib] at this
    refine this.trans ((add_le_add (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))) ?_).trans_eq (two_mul _).symm)
    exact (le_add_self.trans_eq (Finset.sum_range_add (f · v) d _).symm).trans (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega)))
  · simp only [f, lintegral_indicator_one (measurableSet_toMeasurable ..), measure_toMeasurable]
    grw [Finset.sum_le_card_nsmul _ _ _ fun j _ => h j]
    apply le_of_eq; simp; ring

variable {F : Type} [Field F] [NumberField F]

end Maass.Legs.Square
