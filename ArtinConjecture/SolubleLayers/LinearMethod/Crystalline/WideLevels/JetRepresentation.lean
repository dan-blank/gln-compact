import ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.LocalHolomorphy
import ArtinConjecture.SolubleLayers.LinearMethod.ArtinMap
import ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Defs
import ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Statement
import ArtinConjecture.SolubleLayers.SelmerGroups.Duality.PoitouTate
import ArtinConjecture.SolubleLayers.SelmerGroups.Lines.DeepPrimes
import ArtinConjecture.SolubleLayers.SelmerGroups.Bundles.Basic
import ArtinConjecture.SolubleLayers.LinearMethod.LimitField
import ArtinConjecture.SolubleLayers.PadicPeriods.Hodge
import ArtinConjecture.SolubleLayers.LinearMethod.LimitFieldLemmas
import ArtinConjecture.SolubleLayers.LinearMethod.WeightLemmas
import ArtinConjecture.SolubleLayers.BoundaryPoints.Local.LocalGroups
import ArtinConjecture.SolubleLayers.BoundaryPoints.BoundaryRing.Defs
import ArtinConjecture.SolubleLayers.FittingIdeals.BasicData
import ArtinConjecture.SolubleLayers.PadicPeriods.SenTheorem
import ArtinConjecture.SolubleLayers.Algebra.Determinants.NewtonIdentities
noncomputable section
namespace ArtinSoluble.L.Crys.WideLevels
open Filter Topology
variable {p : ℕ} [hp : Fact p.Prime] {C A : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] 
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  

theorem continuous_of_isCont {R F T : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [NormedCommRing F] [TopologicalSpace T] {ι : R →+* F}
    (h : IsPoint ι) {f : T → R} (c : IsCont R f) : Continuous fun t => ι (f t) := by
  obtain ⟨M, ρ, h0, h1, h⟩ := h
  refine Metric.continuous_iff'.2 fun t ε hε => ?_
  obtain ⟨n, hn⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul M).eventually_lt_const (u := ε) (by simpa)).exists
  filter_upwards [isCont_self_iff.1 c n t] with x m
  rw [dist_eq_norm, ← map_sub]; exact (h n _ m).trans_lt hn


end ArtinSoluble.L.Crys.WideLevels
