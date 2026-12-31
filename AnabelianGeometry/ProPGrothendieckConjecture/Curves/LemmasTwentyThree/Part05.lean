import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part04

noncomputable section
namespace ProPGrothendieck.CurveTowers.W.X
open IntermediateField ProPGrothendieck.CurveTowers.S Filter PowerSeries
open ProPGrothendieck.CurveTowers.A.H (HasOrderAt₂ PlacesInDistinctOrbits PlaceCondition HasDivisor₂ IsLevelMapOver)
open scoped Pointwise
def IsGluedSection {p : ℕ} (X : S.CharPTower p) (G : Set X.E) (j : ℕ) (h : X.E) : Prop := ∀ W, IsPlaceTrivialOnConstants X.k W → ∀ y ∈ G, y ≠ 0 → (∀ z ∈ G, z / y ∈ W) → h / y ^ p ^ j ∈ W ∧ ∀ W' (σ : X.k ≃+* X.k), IsPlaceTrivialOnConstants X.k W' →
  (∀ z ∈ G, ∀ a, X.HasValueAtPlace₈ W (z / y) a → X.HasValueAtPlace₈ W' (z / y) (σ a)) → ∀ a, X.HasValueAtPlace₈ W (h / y ^ p ^ j) a → X.HasValueAtPlace₈ W' (h / y ^ p ^ j) (σ a)
end ProPGrothendieck.CurveTowers.W.X
