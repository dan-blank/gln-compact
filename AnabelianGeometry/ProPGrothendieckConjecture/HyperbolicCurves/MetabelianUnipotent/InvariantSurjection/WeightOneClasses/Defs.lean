import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.IsolatedRows
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.GenericForms.ClassImageUpToCocycle

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] (A : Cu X Q)
def weightOneFormProperties : Prop := (∀ V, ∃ G, A.Lw ⊤ G ∧ A.IsRegularAtPlace ⊤ G V) ∧ (∀ V : A.P, ∃ G, A.Lw ⊤ G ∧ X.ev V G ≠ 0) ∧ A.NonhyperellipticSeparation ∧ (∀ G m (V : Fin m → A.P), A.IsZeroSetRepresentatives ⊤ G V → 3 ≤ m) ∧
  ∀ V : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] V → ∀ s ∈ A.J, s • V = V → (∀ l, NodalCurveWithGroup.IsCharacterCocyclePair (p := p) ⊤ 1 l → l (A.π s) = 0) → A.π s = 1
end
end ProPGrothendieck.HyperbolicCurves
