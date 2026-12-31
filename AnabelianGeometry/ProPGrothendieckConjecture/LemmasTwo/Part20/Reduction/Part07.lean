import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Reduction.Part09
import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Reduction.Part04

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S
open Filter Topology Module Function ProPGrothendieck.AbsoluteGenusZero ProPGrothendieck.AbsoluteGenusZero.N ProPGrothendieck.CurvesOverTowers ProPGrothendieck.SenTheoryCharts ProPGrothendieck.CuspidalExtension AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open scoped Pointwise
def PointsToValuations : Prop := CurvesOverTowers.ForallCurvesWithCusps fun p _ X W => ∀ m r c (g o : X.Au) (χ : X.Au → ZMod (p ^ m * p)) (v : Fin r → SheetVertexData X) (C : IntermediateField (Qb p) X.Ω) (d s : ConstantPreservingAutomorphisms (Qb p) X.Ω) (S : Set ℕ), W.IsHyperbolic₂ → W.RankCuspCondition r c → W.IsHomExtendedByZero (pure 0) χ → IsInertiaFixingCharacter W χ g → o ∈ W.J → χ o = 1 → (∀ u, u ∈ X.PointwiseFixingSubgroup C ↔ u ∈ W.J ∧ χ u = 0) →
  d.1.1 = o.toRingEquiv → s.1.1 = g.toRingEquiv → (∃ t, Transcendental (Qb p) t ∧ W.J ≤ X.PointwiseFixingSubgroup {t} ∧ g t = t) → (∀ i, IsArtinSchreierVertex W (v i) χ ∧ (∀ j, ∀ s ∈ W.J, ∀ V ∈ (v i).P, s • V ∈ (v j).P → i = j) ∧ ∃ u ∈ W.J, (v i).ShiftsReductionBy (u⁻¹ * g) 0 ∧ (χ u).val ∈ S) → CyclicCoveringWithTails C d s m S
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S
