import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.CleanQuotient.TorsionCoset.ActionCommutes
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.LeafPullback.DerivationPullback
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.Jets.TorsionPointJets
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.Theorems
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferenceQuotients.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.NormalizedTraces.Main

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.U.TorsionCoset

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.J AbsoluteGrothendieck.PolydiscTaylorSeries.Gd AbsoluteGrothendieck.GaussPointSenTheory.SenOperator MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {d' e' : ℕ} {act' : padicInertiaSubgroup p →* (padicRationalSpace p (d' + 1 + e') ≃ₗ[ℚ_[p]] padicRationalSpace p (d' + 1 + e'))}
    {c' : Fin (d' + 1) → (padicRationalSpace p (d' + 1 + e') →+ ℂ_[p])} {up' : Fin e' → (padicRationalSpace p (d' + 1 + e') →+ ℂ_[p])}
    {S : W4Base p Cp G} {L : LeafData S} {h : ℕ}

theorem ds_subst_eq_sum_subst_pderiv (Y : leafFunctionData S L) {a : Fin h → S.PS} (ha : HasSubst a)
    (F : MvPowerSeries (Fin h) Cp) :
    Y.ds (subst a F) = ∑ i, subst a (pderiv (R := Cp) i F) * Y.ds (a i) := by
  simp only [Y.derivationEq, AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.th_dprime, AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.pderiv_subst_mvPowerSeries_chain_rule ha, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  ring

theorem T_pderiv {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {z : Fin h → ℂ_[p]}
    (hz : ∀ i, ‖z i‖ ≤ r) {f : padicComplexPowerSeries p h} (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] h r) (i : Fin h) :
    pderiv (R := ℂ_[p]) i (taylorSeriesAt z f) = taylorSeriesAt z (pderiv (R := ℂ_[p]) i f) := by
  ext K
  rw [coeff_pderiv, taylorSeriesAt_coeff, taylorSeriesAt_coeff, taylorCoeffAt_pderiv hr0 hr1 hz hf i K]
  push_cast
  ring

variable (O : baseLyingOverHodgeTateDatum d' e' act' c' up' S) (Y : leafFunctionData S L)
  {q : padicRationalSpace p h →ₗ[ℚ_[p]] padicRationalSpace p (d' + 1 + e')} {ze : Fin h → ℂ_[p]}

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.U.TorsionCoset
