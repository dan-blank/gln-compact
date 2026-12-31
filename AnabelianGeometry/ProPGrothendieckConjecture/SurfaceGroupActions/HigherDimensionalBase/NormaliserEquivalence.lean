import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.CurvePlacesDefs
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.Main

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.M
open ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
theorem normaliser_condition_iff : SurfaceActionWeightCriterion.AA fun _ _ _ Z A => IsPotentiallyCurveAction Z A ↔ Z.ExistsTowerActedOn A := by
  intro p _ Y Z A l
  refine ⟨fun ⟨k, hk, C⟩ => weightCriterion_cu_holds p Y Z A l k hk C, fun ⟨T, hT, hB⟩ => ?_⟩
  obtain ⟨U, hU⟩ := hB ∅
  obtain ⟨Z', ex, l1, l2⟩ := weightCriterion_qu_holds p Y Z A l
  obtain ⟨U', hU'⟩ := l2.2 U
  obtain ⟨k, hk, Ω, a, b, c, M, θ, h, c1, c2, c3, c4, c5⟩ := exists_finiteDimensional_cu openImage_fn_holds Z' ex T hT U' fun e he => by
    obtain ⟨e', a1, a2, a3, a4⟩ := hU' e trivial he
    exact a3 ▸ a4 ▸ hU e' a1 a2
  refine ⟨k, hk, Ω, a, b, c, M, θ, h, c1, c2, c3, c4, fun s σ d u ⟨e, he, a1, a2⟩ => c5 s σ d u ?_⟩
  obtain ⟨e', -, b1, b2⟩ := l1.1 e he
  exact ⟨e', b1 ▸ a1, b2 ▸ a2⟩
end ProPGrothendieck.SurfaceActionLimitTower.M
