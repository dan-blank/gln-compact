import ArtinConjecture.SolubleLayers.PadicPeriods.Polydisc
set_option autoImplicit false
open Filter Topology
open scoped Nat

namespace ArtinGaloisProofs.ctr
variable {p : ℕ} [hp : Fact p.Prime]

lemma fact_norm_tendsto : Tendsto (fun n : ℕ => ‖((n ! : ℕ) : ℚ_[p])‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hp1
  refine ⟨p ^ k, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_norm]
  have hd0 : p ^ k ∣ n ! := (Nat.dvd_factorial (pow_pos hp.out.pos k) le_rfl).trans (Nat.factorial_dvd_factorial hn)
  have hd : (p : ℤ) ^ k ∣ ((n ! : ℕ) : ℤ) := by exact_mod_cast hd0
  have := (Padic.norm_int_le_pow_iff_dvd (p := p) ((n ! : ℕ) : ℤ) k).2 hd
  rw [Int.cast_natCast] at this
  refine this.trans_lt ?_
  rwa [zpow_neg, zpow_natCast, ← inv_pow]

end ArtinGaloisProofs.ctr
