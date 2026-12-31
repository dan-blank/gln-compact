import AnabelianGeometry.AbsoluteGrothendieckConjecture.IwasawaAlgebraModules.IdealsAndModules
namespace AbsoluteGrothendieck.IwasawaAlgebraModules.IwasawaAlgebraUnits
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.IwasawaAlgebraModules
  MvPowerSeries Matrix Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem uni_cont {X : Type} [TopologicalSpace X] {h n j m : ℕ}
    (π : padicIntMvPowerSeries p h →ₗ[ℤ_[p]] (Fin m → ℤ_[p])) (hπ : Coord p h n j π) (F : X → padicIntMvPowerSeries p h)
    (hF : ∀ k, IsLocallyConstant fun v => Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (F v)) (a : Fin m) :
    Continuous fun v => π (F v) a := by
  refine continuous_iff_continuousAt.mpr fun v0 => ?_
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hε
  obtain ⟨k', hk'⟩ := hπ.2.2 k
  have hopen := (hF k').isOpen_fiber (Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k') (F v0))
  filter_upwards [hopen.mem_nhds rfl] with v hv
  have hmem : F v - F v0 ∈ padicSeriesMaximalIdeal p h ^ k' := Ideal.Quotient.eq.mp hv
  have hd := hk' _ hmem a
  rw [map_sub, Pi.sub_apply] at hd
  rw [dist_eq_norm]
  calc ‖π (F v) a - π (F v0) a‖ ≤ (p : ℝ) ^ (-(k : ℤ)) :=
        (PadicInt.norm_le_pow_iff_mem_span_pow _ _).mpr (Ideal.mem_span_singleton.mpr hd)
    _ < ε := hk
end
end AbsoluteGrothendieck.IwasawaAlgebraModules.IwasawaAlgebraUnits
