import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.SemisimpleJets.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.TorsionTranslations
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.SenOperator.Jets
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.SenOperatorJets.FormalExponential

namespace AbsoluteGrothendieck.OpenSubgroupModule.Jet
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.J MvPowerSeries Filter Topology
open AbsoluteGrothendieck.L0 (form chi shift dZ)
noncomputable section

variable {p : ℕ} [Fact p.Prime] {h : ℕ}

def seriesOrderGeIdeal₂ (p : ℕ) [Fact p.Prime] (h j : ℕ) : Ideal (padicComplexPowerSeries p h) where
  carrier := {f | ∀ I, multiIndexTotalDegree I < j → coeff I f = 0}
  add_mem' := fun ha hb I hI => by rw [map_add, ha I hI, hb I hI, add_zero]
  zero_mem' := fun I _ => map_zero _
  smul_mem' := fun g f hf I hI => by
    classical
    rw [smul_eq_mul, coeff_mul]
    refine Finset.sum_eq_zero fun q hq => ?_
    have e := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
    have := multiIndexTotalDegree_add q.1 q.2
    rw [e] at this
    rw [hf q.2 (by omega), mul_zero]

theorem mul_pderiv_mem_seriesOrderGeIdeal₂ {j : ℕ} {f g : padicComplexPowerSeries p h} (hf : f ∈ seriesOrderGeIdeal₂ p h j) (hg : constantCoeff g = 0) (i : Fin h) :
    g * pderiv (R := ℂ_[p]) i f ∈ seriesOrderGeIdeal₂ p h j := fun I hI => by
  classical
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun q hq => ?_
  have e := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
  by_cases h0 : q.1 = 0
  · rw [h0, coeff_zero_eq_constantCoeff_apply, hg, zero_mul]
  · have h1 := multiIndexTotalDegree_add q.1 q.2
    have h2 : multiIndexTotalDegree q.1 ≠ 0 := fun hh => h0 (eq_zero_of_multiIndexTotalDegree_eq_zero hh)
    have h3 := multiIndexTotalDegree_add q.2 (Finsupp.single i 1)
    rw [e] at h1
    rw [multiIndexTotalDegree_single] at h3
    rw [coeff_pderiv, hf _ (by omega), zero_mul, mul_zero]

theorem euler_mem_seriesOrderGeIdeal (N : Matrix (Fin h) (Fin h) ℂ_[p]) {j : ℕ} {f : padicComplexPowerSeries p h} (hf : f ∈ seriesOrderGeIdeal₂ p h j) :
    LogarithmicVectorField p N f ∈ seriesOrderGeIdeal₂ p h j :=
  sum_mem fun i _ => mul_pderiv_mem_seriesOrderGeIdeal₂ hf (by simp [AbsoluteGrothendieck.W71.Sn.constantCoeff_log_coordinate]) i

end
end AbsoluteGrothendieck.OpenSubgroupModule.Jet
