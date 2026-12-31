import AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.Factorization.PrincipalUnitLogarithms
namespace AbsoluteGrothendieck.DeterminantFactorization.TelescopingFactorization
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  MvPowerSeries Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {p : ℕ} [Fact p.Prime]

theorem isAugmentationAddCocycle_sub (hPU : GroupRingSubstitutionRules p) {h : ℕ} {H : Subgroup (padicInertiaSubgroup p)} {a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]}
    {ν ν' : padicInertiaSubgroup p → padicIntMvPowerSeries p h} (h1 : IsAugmentationAddCocycle p H a ν) (h2 : IsAugmentationAddCocycle p H a ν') : IsAugmentationAddCocycle p H a fun σ => ν σ - ν' σ := by
  refine ⟨fun I => ?_, fun σ hσ => ?_, fun σ hσ τ hτ => ?_⟩
  · simp only [map_sub]
    exact (h1.1 I).sub (h2.1 I)
  · rw [map_sub, h1.2.1 σ hσ, h2.2.1 σ hσ, sub_zero]
  · beta_reduce
    rw [h1.2.2 σ hσ τ hτ, h2.2.2 σ hσ τ hτ, push_sub_of_rules hPU]
    abel
theorem act_tw_of_isOpen (j : ℕ) {H : Subgroup (padicInertiaSubgroup p)} (hH : IsOpen (H : Set (padicInertiaSubgroup p))) : Act p H (tw p j) := by
  refine ⟨hH, by simp [tw, inertiaCyclotomicCharVal], fun σ _ τ _ => ?_, fun i k => ?_⟩
  · simp [tw, inertiaCyclotomicCharVal, smul_smul, mul_comm]
  · simp only [tw, Matrix.smul_apply, smul_eq_mul]
    exact (inertiaCyclotomicChar_cont.mul continuous_const).continuousOn
end
end AbsoluteGrothendieck.DeterminantFactorization.TelescopingFactorization
