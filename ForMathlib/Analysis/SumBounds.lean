import ForMathlib.Compatibility02.Lemmas

open Finset

namespace Real

theorem sum_exp_neg_pow_natAbs_le {s : ℝ} (pos : 0 < s) (t : Finset ℤ) :
    ∑ z ∈ t, exp (-s) ^ z.natAbs ≤ 1 + 2 / s := by
  set x := exp (-s)
  have x_le : x * (s + 1) ≤ 1 := by grw [add_one_le_exp, ← exp_add, neg_add_cancel, exp_zero]
  have geometric :=
    hasSum_geometric_of_lt_one (exp_nonneg _) (exp_lt_one_iff.2 (neg_neg_of_pos pos) : x < 1)
  have both : HasSum (fun z : ℤ => x ^ z.natAbs) ((1 - x)⁻¹ + (1 - x)⁻¹ * x) :=
    .of_nat_of_neg_add_one geometric (geometric.mul_right x)
  grw [sum_le_hasSum t (by bound) both, ← mul_one_add, inv_mul_le_iff₀ (by simpa [x])]
  field_simp
  linarith

theorem one_add_le_mul_exp {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) :
    1 + t ≤ (1 + ε⁻¹) * exp (t * ε) :=
  calc 1 + t ≤ 1 + t + (t * ε + ε⁻¹) := le_add_of_nonneg_right (by positivity)
    _ = (1 + ε⁻¹) * (t * ε + 1) := by field
    _ ≤ _ := by grw [add_one_le_exp]

theorem one_add_log_pow_le_rpow {x ε : ℝ} (hx : 1 ≤ x) (hε : 0 < ε) (n : ℕ) :
    (1 + log x) ^ n ≤ (1 + ε⁻¹) ^ n * x ^ (ε * n) := by
  have nonneg := log_nonneg hx
  grw [one_add_le_mul_exp hε nonneg, ← rpow_def_of_pos (by positivity), mul_pow,
    rpow_mul_natCast (by positivity)]

theorem sum_Icc_filter_dvd_le {f : ℕ → ℝ} (hf : ∀ m, 0 ≤ f m) {q : ℕ} (hq : 0 < q) (M : ℕ) :
    ∑ m ∈ Icc 1 M with q ∣ m, f m ≤ ∑ k ∈ Icc 1 M, f (q * k) := by
  rw [← sum_image (mul_right_injective₀ hq.ne').injOn]
  refine sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_) fun m _ _ ↦ hf m
  obtain ⟨hm, k, rfl⟩ := mem_filter.1 hm
  obtain ⟨pos, le⟩ := mem_Icc.1 hm
  exact mem_image_of_mem _ (mem_Icc.2 ⟨by nlinarith, by nlinarith⟩)

end Real

open MeasureTheory in
theorem RCLike.hasSum_pi_prod {𝕜 L κ : Type*} [RCLike 𝕜] [Fintype L] [Countable κ] {f : L → κ → 𝕜}
    {s : L → 𝕜} (hf : ∀ l, HasSum (f l) (s l)) :
    HasSum (fun n : L → κ ↦ ∏ l, f l (n l)) (∏ l, s l) := by
  let _ : MeasurableSpace κ := ⊤
  have count : Measure.pi (fun _ : L ↦ .count) = (.count : Measure (L → κ)) :=
    Measure.ext_of_singleton fun n ↦ by simp
  have integrable (l) : Integrable (f l) .count := integrable_count_iff.2 (hf l).summable.norm
  have product : Integrable (fun n : L → κ ↦ ∏ l, f l (n l)) .count :=
    count ▸ .fintype_prod integrable
  rw [(integrable_count_iff.1 product).of_norm.hasSum_iff]
  simpa [count, integral_countable, product, integrable, (hf _).tsum_eq] using
    integral_fintype_prod_eq_prod f (μ := fun _ ↦ .count)
