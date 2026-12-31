import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.TraceDeterminantStatements
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.FoxCalculus
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SymplecticForm.Row

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix MvPowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open scoped MvPowerSeries.WithPiTopology
theorem y2_ev {I J B S : Type} [Finite I] [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B] [CommRing S] [UniformSpace S] [IsUniformAddGroup S] [IsTopologicalRing S] [CompleteSpace S] [T2Space S]
    [IsLinearTopology S S] (φ : B →+* MvPowerSeries J S) (c : Continuous φ) (a : I → MvPowerSeries J S) (ha : ∀ i, IsTopologicallyNilpotent (constantCoeff (a i))) :
    ∃ ev : MvPowerSeries I B →+* MvPowerSeries J S, Continuous ev ∧ (∀ r, ev (C r) = φ r) ∧ ∀ i, ev (X i) = a i := by
  have he : HasEval a := ⟨fun i => LinearTopology.isTopologicallyNilpotent_of_constantCoeff (ha i), by simp [Filter.cofinite_eq_bot]⟩
  exact ⟨eval₂Hom c he, coe_eval₂Hom c he ▸ continuous_eval₂ c he, fun i => by rw [coe_eval₂Hom, eval₂_C], fun i => by rw [coe_eval₂Hom, eval₂_X]⟩
end ProPGrothendieck.IR
