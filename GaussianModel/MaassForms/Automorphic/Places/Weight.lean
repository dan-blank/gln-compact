import GaussianModel.MaassForms.Automorphic.LSeries.PrimeSums
import GaussianModel.Foundations.Integers.PrimeIntervals

noncomputable section
namespace Maass.Automorphic.PrimeDensity.Selection
open Filter Topology Set Real Series GaussianFoundations.Integers
variable {a : ℕ → ℝ}

theorem tendsto_neg_log : Tendsto (fun s : ℝ => -log (s - 1)) (𝓝[>] 1) atTop :=
  tendsto_neg_atBot_atTop.comp (tendsto_log_nhdsGT_zero.comp (((continuous_sub_right 1).tendsto' _ _ (sub_self _)).inf (by simp)))

theorem tendsto_div_log {f : ℝ → ℝ} {C : ℝ} (h : ∀ᶠ s in 𝓝[>] 1, |f s + log (s - 1)| ≤ C) : Tendsto (fun s => f s / -log (s - 1)) (𝓝[>] 1) (𝓝 1) := by
  refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' ?_ (tendsto_neg_log.const_div_atTop C))
  filter_upwards [h, tendsto_neg_log.eventually_gt_atTop 0] with s h p
  rw [div_sub_one p.ne', sub_neg_eq_add, norm_div, norm_of_nonneg p.le]
  exact div_le_div_of_nonneg_right h p.le

theorem tendsto_prime_zeta : Tendsto (fun s : ℝ => (∑' p : Nat.Primes, (p : ℝ) ^ (-s)) / -log (s - 1)) (𝓝[>] 1) (𝓝 1) := by
  obtain ⟨C, h⟩ := log_series (q := fun _ => 1) (K := 1) (by simp) rfl (by simp) fun p P => ⟨1, by simp [P.two_le]⟩
  refine tendsto_div_log (C := C + 1) ?_
  filter_upwards [(tendsto_sub_mul_tsum_nat_rpow.log one_ne_zero).abs.eventually_le_const (u := 1) (by simp),
    tendsto_sub_mul_tsum_nat_rpow.eventually_ne one_ne_zero, self_mem_nhdsWithin] with s u v (l : 1 < s)
  have k := h s l (by simpa)
  rw [log_mul (left_ne_zero_of_mul v) (right_ne_zero_of_mul v)] at u
  simp only [one_mul, one_div, ← rpow_neg (Nat.cast_nonneg _), abs_le] at k u ⊢
  constructor <;> linarith

end Maass.Automorphic.PrimeDensity.Selection
