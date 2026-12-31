import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.Jets.LeafTaylorMap
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.Statement

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageLeafPullback

open AbsoluteGrothendieck.GaussPointSenTheory.J AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.Stmt
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {d e : ℕ} {act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e))}
    {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    {S : W4Base p Cp G} {L : LeafData S} (O : liesOverOpenImage d e act c up S) (Y : leafFunctionData S L)

theorem mem_tateAlgebraEqualRadius_of_coeff_le_one {g : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {f : MvPowerSeries (Fin g) Cp}
    (hf : ∀ I, ‖coeff I f‖ ≤ 1) : f ∈ tateAlgebraEqualRadius Cp g r := by
  show MvPowerSeries.IsRestricted _ _
  have ht := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.radPow_tendsto (g := g) (rh := fun _ => r) (fun _ => ⟨hr0, hr1⟩)
  refine squeeze_zero (fun t => mul_nonneg (norm_nonneg _) (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradius_prod_pow_pos₂
    (fun _ => hr0) t).le) (fun t => ?_) ht
  calc ‖coeff t f‖ * t.prod (fun i e => (fun _ : Fin g => r) i ^ e)
      ≤ 1 * t.prod (fun i e => (fun _ : Fin g => r) i ^ e) :=
        mul_le_mul_of_nonneg_right (hf t) (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradius_prod_pow_pos₂ (fun _ => hr0) t).le
    _ = _ := one_mul _

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageLeafPullback
