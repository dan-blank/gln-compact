import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.FreeBases
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SecondMoment.TorsionPointStabilizer

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo MvPowerSeries Matrix Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem senMatrixAt_zero_apply {h R : ℕ} (c : ℂ_[p])
    (Th : Fin R × (Fin h →₀ ℕ) → Fin R × (Fin h →₀ ℕ) → ℂ_[p]) (i j : Fin R) :
    senMatrixAt p c 0 Th i j = senMatrixConstTerm p Th i j := by
  unfold senMatrixAt evalCpPowerSeries
  rw [tsum_eq_single 0]
  · rw [show coeff 0 (senMatrixSeries p c Th i j) = Th (i, 0) (j, 0) * (c ^ (0 : Fin h →₀ ℕ).degree)⁻¹
      from rfl]
    simp [senMatrixConstTerm]
  · intro M hM
    obtain ⟨k, hk⟩ : ∃ k, M k ≠ 0 := by
      by_contra hc
      exact hM (Finsupp.ext fun k => by_contra fun hk => hc ⟨k, hk⟩)
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (by simp [zero_pow hk]), mul_zero]

theorem isPPowerOrderChar_one {F : Type} [Group F] [TopologicalSpace F] :
    IsPPowerOrderChar p (⊤ : Subgroup F) (1 : (⊤ : Subgroup F) →* ℂ_[p]ˣ) :=
  ⟨IsLocallyConstant.of_constant _ fun _ _ => rfl, 0, fun v => by simp⟩

theorem rankOneBaseCp_iota_inertiaCyclotomicChar (σ : padicInertiaSubgroup p) :
    (rankOneBaseCp p).ι ((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p]) = cyclotomicCharCp p σ := rfl

theorem chiC_ne (σ : padicInertiaSubgroup p) (h : inertiaCyclotomicChar p σ ≠ 1) : cyclotomicCharCp p σ ≠ 1 := by
  intro hc
  apply h
  rw [cyclotomicCharCp, ← map_one (algebraMap ℚ_[p] ℂ_[p])] at hc
  have h1 := (algebraMap ℚ_[p] ℂ_[p]).injective hc
  have h2 : ((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p]) = 1 := Subtype.ext (by simpa using h1)
  exact Units.val_eq_one.1 h2

theorem inertia_smul_one_complexPadic (σ : padicInertiaSubgroup p) : σ • (1 : ℂ_[p]) = 1 := by
  have e := map_one (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ)
  rw [MulSemiringAction.toRingHom_apply] at e
  exact e

theorem inertia_smul_zero_complexPadic (σ : padicInertiaSubgroup p) : σ • (0 : ℂ_[p]) = 0 := by
  have e := map_zero (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ)
  rw [MulSemiringAction.toRingHom_apply] at e
  exact e

theorem inertia_smul_sum_mul_fin {n : ℕ} (σ : padicInertiaSubgroup p) (f u : Fin n → ℂ_[p]) :
    σ • ∑ j, f j * u j = ∑ j, σ • f j * σ • u j := by
  have e := map_sum (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) (fun x => f x * u x)
    Finset.univ
  simp only [map_mul, MulSemiringAction.toRingHom_apply] at e
  exact e

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Core
