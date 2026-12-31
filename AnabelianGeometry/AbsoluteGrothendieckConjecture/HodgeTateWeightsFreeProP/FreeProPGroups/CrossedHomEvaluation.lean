import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.EvaluationHom
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Defs

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices

open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B MvPowerSeries

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem continuous_evalPadicIntSeries_of_locallyConstant {X : Type} [TopologicalSpace X] {d : ℕ} (z : Fin d → ℂ_[p])
    (hz : ∀ k, ‖z k‖ < 1) (G : X → padicIntMvPowerSeries p d)
    (hG : ∀ k, IsLocallyConstant fun x => Ideal.Quotient.mk (padicSeriesMaximalIdeal p d ^ k) (G x)) :
    Continuous fun x => evalPadicIntSeries p z (G x) := by
  obtain ⟨s, -, hs1, hs⟩ := exists_norm_evalPadicIntSeries_le_pow p z hz
  rw [Metric.continuous_iff']
  intro a ε hε
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hs1
  filter_upwards [(hG k).eventually_eq a] with x hx
  rw [dist_eq_norm, ← seriesEvalRingHom_apply p z hz, ← seriesEvalRingHom_apply p z hz, ← map_sub,
    seriesEvalRingHom_apply]
  exact (hs k _ (Ideal.Quotient.eq.mp hx)).trans_lt hk

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices
