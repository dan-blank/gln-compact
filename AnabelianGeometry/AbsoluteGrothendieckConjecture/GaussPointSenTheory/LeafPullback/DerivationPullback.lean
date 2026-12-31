import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.LeafPullback.LogarithmicDerivative

namespace AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {d e : ℕ} {act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e))}
    {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    {S : W4Base p Cp G} {L : LeafData S}

theorem th_pderiv_map {K K' : Type*} [CommRing K] [CommRing K'] (φ : K →+* K') {h : ℕ}
    (i : Fin h) (f : MvPowerSeries (Fin h) K) :
    MvPowerSeries.map φ (pderiv (R := K) i f) = pderiv (R := K') i (MvPowerSeries.map φ f) := by
  ext n
  rw [coeff_map, coeff_pderiv, coeff_pderiv, coeff_map, map_mul, map_add, map_natCast, map_one]

theorem derivation_finset_sum_apply₂ {g : ℕ} {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (D : ι → Derivation R (MvPowerSeries (Fin g) R) (MvPowerSeries (Fin g) R)) (f : MvPowerSeries (Fin g) R) :
    (∑ i ∈ s, D i) f = ∑ i ∈ s, D i f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

theorem th_dprime {g : ℕ} (gc : Fin g → MvPowerSeries (Fin g) Cp) (f : MvPowerSeries (Fin g) Cp) :
    vectorFieldDerivation gc f = ∑ k, gc k * pderiv (R := Cp) k f := by
  unfold vectorFieldDerivation
  rw [derivation_finset_sum_apply₂]
  rfl

end

end AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃
