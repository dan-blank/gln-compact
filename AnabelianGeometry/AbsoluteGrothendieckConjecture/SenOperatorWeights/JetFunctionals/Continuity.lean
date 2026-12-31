import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.TorsionTranslations
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.LeafPullback.Cocycle

namespace AbsoluteGrothendieck.OpenSubgroupModule.JetA
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf MvPowerSeries Filter Topology
open AbsoluteGrothendieck.L0 (shift)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ} {ζ : Fin h → ℂ_[p]}

theorem jetFunctional_eq_sum_coeff {R j : ℕ} (l : (Fin R → padicComplexPowerSeries p h) →ₗ[ℂ_[p]] ℂ_[p])
    (hl : ∀ x : Fin R → padicComplexPowerSeries p h, (∀ r I, Finsupp.degree I < j → coeff I (x r) = 0) → l x = 0)
    (x : Fin R → padicComplexPowerSeries p h) :
    l x = ∑ r, ∑ I ∈ (Finsupp.finite_of_degree_lt (σ := Fin h) j).toFinset,
      coeff I (x r) * l (Pi.single r (monomial I 1)) := by
  classical
  have e : ∑ r, ∑ I ∈ (Finsupp.finite_of_degree_lt (σ := Fin h) j).toFinset,
      coeff I (x r) * l (Pi.single r (monomial I 1)) =
      l (∑ r, ∑ I ∈ (Finsupp.finite_of_degree_lt (σ := Fin h) j).toFinset,
        coeff I (x r) • (Pi.single r (monomial I 1) : Fin R → padicComplexPowerSeries p h)) := by
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [e, ← sub_eq_zero, ← map_sub]
  refine hl _ fun r I hI => ?_
  rw [Pi.sub_apply, map_sub, sub_eq_zero, Finset.sum_apply, Finset.sum_eq_single r, Finset.sum_apply, map_sum,
    Finset.sum_eq_single I]
  · simp
  · intro J _ hJ
    simp [coeff_monomial, Ne.symm hJ]
  · intro hn
    exact absurd (by simpa using hI) hn
  · intro r' _ hr'
    simp [Finset.sum_apply, Pi.single_eq_of_ne (Ne.symm hr')]
  · simp

end
end AbsoluteGrothendieck.OpenSubgroupModule.JetA
