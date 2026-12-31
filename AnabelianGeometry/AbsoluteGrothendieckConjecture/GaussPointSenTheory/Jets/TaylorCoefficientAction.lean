import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.Jets.Defs
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TaylorSeries.TorsionSubstitution
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.KummerCocycle.CoboundaryOnKernel

namespace AbsoluteGrothendieck.GaussPointSenTheory.J

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd
  AbsoluteGrothendieck.PolydiscTaylorSeries.Gd AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem a_smul_cont (σ : padicInertiaSubgroup p) :
    Continuous (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) := by
  refine AddMonoidHomClass.continuous_of_bound _ 1 fun a => ?_
  rw [one_mul]
  exact ((rankOneBaseCp p).isom σ a).le

theorem a_smul_mem {h : ℕ} {r : ℝ} (σ : padicInertiaSubgroup p) {f : padicComplexPowerSeries p h}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] h r) :
    (fun I => σ • coeff I f : padicComplexPowerSeries p h) ∈ tateAlgebraEqualRadius ℂ_[p] h r := by
  show MvPowerSeries.IsRestricted _ _
  have hf' : MvPowerSeries.IsRestricted _ f := hf
  unfold MvPowerSeries.IsRestricted at hf' ⊢
  refine hf'.congr fun t => ?_
  show ‖coeff t f‖ * _ = ‖σ • coeff t f‖ * _
  rw [show ‖σ • coeff t f‖ = ‖coeff t f‖ from (rankOneBaseCp p).isom σ _]

theorem a_smul_gauss {h : ℕ} {r : ℝ} (σ : padicInertiaSubgroup p) {f : padicComplexPowerSeries p h}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] h r) :
    polyradiusGaussNorm (fun _ : Fin h => r) (fun I => σ • coeff I f : padicComplexPowerSeries p h) ≤
      polyradiusGaussNorm (fun _ : Fin h => r) f := by
  refine polyradiusGaussNorm_le_of_norm_coeff_mul_pow_le (polyradiusGaussNorm_const_radius_nonneg r f) fun t => ?_
  show ‖σ • coeff t f‖ * _ ≤ _
  rw [show ‖σ • coeff t f‖ = ‖coeff t f‖ from (rankOneBaseCp p).isom σ _]
  exact norm_coeff_mul_pow_le_polyradiusGaussNorm₂ hf t

theorem taylorCoeffAt_smul_coeff {h : ℕ} {r : ℝ} (hr0 : 0 < r) {z : Fin h → ℂ_[p]} (hzr : ∀ i, ‖z i‖ ≤ r)
    (σ : padicInertiaSubgroup p) (hσz : ∀ i, σ • z i = z i) {f : padicComplexPowerSeries p h} (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] h r)
    (I : Fin h →₀ ℕ) :
    taylorCoeffAt z (fun J => σ • coeff J f : padicComplexPowerSeries p h) I = σ • taylorCoeffAt z f I := by
  have key := (summable_taylorCoeffAt_terms hr0 hzr hf I).map_tsum
    (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) (a_smul_cont σ)
  unfold taylorCoeffAt
  rw [show σ • (∑' J : Fin h →₀ ℕ, coeff J f * ∏ i, (((J i).choose (I i) : ℕ) : ℂ_[p]) *
    z i ^ (J i - I i)) = MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ
      (∑' J : Fin h →₀ ℕ, coeff J f * ∏ i, (((J i).choose (I i) : ℕ) : ℂ_[p]) *
        z i ^ (J i - I i)) from rfl, key]
  congr 1
  funext J
  rw [map_mul, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, map_natCast]
  congr 2
  exact (hσz i).symm

theorem a_fix_z {h n : ℕ} (hn : 1 ≤ n) {z : Fin h → ℂ_[p]} (hz : ∀ i, (1 + z i) ^ (p ^ n) = 1)
    (σ : padicInertiaSubgroup p) (hσ : isOneModPow p n (inertiaCyclotomicCharVal p σ)) (i : Fin h) : σ • z i = z i := by
  have h1 : (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) (1 + z i) = 1 + z i :=
    smul_rootOfUnity_eq_self_of_pow_dvd_chi_sub_one (S := rankOneBaseCp p) hn (hz i) σ hσ
  rw [map_add, map_one] at h1
  exact add_left_cancel h1

end

end AbsoluteGrothendieck.GaussPointSenTheory.J
