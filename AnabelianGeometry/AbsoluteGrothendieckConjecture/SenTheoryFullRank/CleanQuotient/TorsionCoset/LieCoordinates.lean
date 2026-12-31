import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.CleanQuotient.TorsionCoset.EulerOperator

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.U.TorsionCoset

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.J AbsoluteGrothendieck.PolydiscTaylorSeries.Gd AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd AbsoluteGrothendieck.GaussPointSenTheory.SenOperator MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {d' e' : ℕ} {act' : padicInertiaSubgroup p →* (padicRationalSpace p (d' + 1 + e') ≃ₗ[ℚ_[p]] padicRationalSpace p (d' + 1 + e'))}
    {c' : Fin (d' + 1) → (padicRationalSpace p (d' + 1 + e') →+ ℂ_[p])} {up' : Fin e' → (padicRationalSpace p (d' + 1 + e') →+ ℂ_[p])}
    {S : W4Base p Cp G} {L : LeafData S}
    (O : baseLyingOverHodgeTateDatum d' e' act' c' up' S) (Y : leafFunctionData S L)
    {dA eA : ℕ} {actA : padicInertiaSubgroup p →* (padicRationalSpace p (dA + 1 + eA) ≃ₗ[ℚ_[p]] padicRationalSpace p (dA + 1 + eA))}
    {cA : Fin (dA + 1) → (padicRationalSpace p (dA + 1 + eA) →+ ℂ_[p])}
    {upA : Fin eA → (padicRationalSpace p (dA + 1 + eA) →+ ℂ_[p])}
    {q : padicRationalSpace p (dA + 1 + eA) →ₗ[ℚ_[p]] padicRationalSpace p (d' + 1 + e')} {ze : Fin (dA + 1 + eA) → ℂ_[p]}

theorem mvPowerSeries_pderiv_C_mul {g : ℕ} (k : Fin g) (a : Cp) (F : MvPowerSeries (Fin g) Cp) :
    pderiv (R := Cp) k (C a * F) = C a * pderiv (R := Cp) k F := by
  rw [← smul_eq_C_mul, Derivation.map_smul, smul_eq_C_mul]

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.U.TorsionCoset
