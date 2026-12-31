import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.SenOperator.ActionProperties
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.SenOperator.LogBoundedDerivation
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.SenOperator.LogarithmAction

namespace AbsoluteGrothendieck.GaussPointSenTheory.SenOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology Finset

noncomputable section

section Act

variable {p : ℕ} [Fact p.Prime]

theorem chi_tendsto_one_and_sub_one_ne_zero :
    Tendsto (fun σ : padicInertiaSubgroup p => ‖(rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1)‖) (𝓝 1) (𝓝 0) ∧
      ∀ σ : padicInertiaSubgroup p, inertiaCyclotomicCharVal p σ ≠ 1 → (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1) ≠ 0 := by
  have hn : ∀ x : ℤ_[p], ‖(rankOneBaseCp p).ι x‖ = ‖x‖ := fun x => AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.iota_norm x
  refine ⟨?_, fun σ hσ h0 => ?_⟩
  · simp only [hn]
    have hc : Continuous fun σ : padicInertiaSubgroup p => inertiaCyclotomicCharVal p σ := inertiaCyclotomicChar_cont
    have ht := ((hc.sub (continuous_const (y := (1 : ℤ_[p])))).norm).tendsto 1
    simpa [inertiaCyclotomicCharVal] using ht
  · have := hn (inertiaCyclotomicCharVal p σ - 1)
    rw [h0, norm_zero] at this
    exact hσ (sub_eq_zero.1 (norm_eq_zero.1 this.symm))

theorem chi_inv_mul_chi (τ : padicInertiaSubgroup p) : inertiaCyclotomicCharVal p τ⁻¹ * inertiaCyclotomicCharVal p τ = 1 := by
  show ((inertiaCyclotomicChar p τ⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * ((inertiaCyclotomicChar p τ : ℤ_[p]ˣ) : ℤ_[p]) = 1
  rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]

variable {d e : ℕ} {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
  {th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)}

theorem senOperatorE_map_add (f f' : padicComplexPowerSeries p (d + 1 + e)) :
    senDerivation₂ p d e c th (f + f') = senDerivation₂ p d e c th f + senDerivation₂ p d e c th f' := by
  unfold senDerivation₂
  simp only [map_add, mul_add, Finset.sum_add_distrib]

theorem senOperatorE_mul (f f' : padicComplexPowerSeries p (d + 1 + e)) :
    senDerivation₂ p d e c th (f * f') = senDerivation₂ p d e c th f * f' + f * senDerivation₂ p d e c th f' := by
  unfold senDerivation₂
  simp only [Derivation.leibniz, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul,
    Finset.mul_sum]
  exact (add_comm _ _).trans (congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
    (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring))

end Act

end

end AbsoluteGrothendieck.GaussPointSenTheory.SenOperator
