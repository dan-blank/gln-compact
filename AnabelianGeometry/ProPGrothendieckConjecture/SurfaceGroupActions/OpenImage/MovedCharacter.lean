import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageStatements
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SurfaceGroups.ReductionContinuity

noncomputable section
namespace ProPGrothendieck.OpenSubgroupCriterionFirstCase
open ProPGrothendieck.SurfaceActionWeightCriterion
section
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {E : Type} [Group E] (κ : E →* MulAut Y.Q) (hκ : ∀ e, Continuous (κ e))
theorem isClosed_setOf_prime_pow_dvd (n : ℕ) : IsClosed {x : ℤ_[p] | (p : ℤ_[p]) ^ n ∣ x} := by
  have : {x : ℤ_[p] | (p : ℤ_[p]) ^ n ∣ x} = {x | ‖x‖ ≤ (p : ℝ) ^ (-n : ℤ)} :=
    Set.ext fun x => Ideal.mem_span_singleton.symm.trans (PadicInt.norm_le_pow_iff_mem_span_pow x n).symm
  rw [this]
  exact isClosed_le continuous_norm continuous_const
theorem eq_zero_of_forall_prime_pow_dvd₂ (x : ℤ_[p]) (h : ∀ n, (p : ℤ_[p]) ^ n ∣ x) : x = 0 :=
  PadicInt.ext_of_toZModPow.1 fun n => by
    rw [map_zero, ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    exact h n
end
end ProPGrothendieck.OpenSubgroupCriterionFirstCase
