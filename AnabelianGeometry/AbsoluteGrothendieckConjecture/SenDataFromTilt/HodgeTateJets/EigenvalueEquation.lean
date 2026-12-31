import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.HodgeTateJets.GenericStepLemmas

namespace AbsoluteGrothendieck.SenDataFromTilt.J

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt MvPowerSeries Filter Topology
  Matrix

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem tendsto_coe_inertiaCyclotomicCharVal_one :
    Tendsto (fun σ : padicInertiaSubgroup p => (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ)) (𝓝 1) (𝓝 1) := by
  have hcont : Continuous fun σ : padicInertiaSubgroup p => (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) :=
    (rankOneBaseCp p).ι_cont.comp (rankOneBaseCp p).chi_cont
  have h1 : (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p (1 : padicInertiaSubgroup p)) = 1 := by
    simp [inertiaCyclotomicCharVal]
  simpa [h1] using hcont.tendsto 1

theorem norm_coe_inertiaCyclotomicCharVal (σ : padicInertiaSubgroup p) : ‖(rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ)‖ = 1 := by
  rw [AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.iota_norm]
  exact PadicInt.isUnit_iff.1 (inertiaCyclotomicChar p σ).isUnit

theorem coe_inertiaCyclotomicCharVal_ne_one (σ : padicInertiaSubgroup p) (h : inertiaCyclotomicCharVal p σ ≠ 1) : (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ≠ 1 := by
  intro h'
  apply h
  apply AbsoluteGrothendieck.SenOperatorRankOne.TorsionPointNormalForm.injective_rankOneBaseCp_iota p
  rw [h', map_one]

theorem differenceQuotient_geom_sum_identity (a q s d e : ℂ_[p]) (k : ℕ) (ha : a ≠ 1) (hq : q = (a - 1)⁻¹) :
    a ^ k * (q * (s - d) - (e - k * d)) =
      (q * (a ^ k * s - d) - e) + (1 - a ^ k) * e -
        ((∑ j ∈ Finset.range k, a ^ j) - a ^ k * k) * d := by
  have h1 : a - 1 ≠ 0 := sub_ne_zero.2 ha
  have hg : (∑ j ∈ Finset.range k, a ^ j) = q * (a ^ k - 1) := by
    rw [geom_sum_eq ha, hq, div_eq_inv_mul]
  rw [hg]
  ring

end

end AbsoluteGrothendieck.SenDataFromTilt.J
