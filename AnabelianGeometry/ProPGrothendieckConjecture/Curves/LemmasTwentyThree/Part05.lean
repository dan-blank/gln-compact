import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part04

noncomputable section
namespace ProPGrothendieck.CurveTowers.W.X
open IntermediateField ProPGrothendieck.CurveTowers.S Filter PowerSeries
open ProPGrothendieck.CurveTowers.A.H (HasOrderAt₂ PlacesInDistinctOrbits PlaceCondition HasDivisor₂ IsLevelMapOver)
open scoped Pointwise
section
variable {p : ℕ} (X : S.CharPTower p) (V : Subgroup X.F) {I : Type} (S : I → ValuationSubring X.E)
def IsRegularFormAt (W : ValuationSubring X.E) (m : X.E) : Prop := ∀ s, X.IsParameterAtPlace W s → m / X.d s ∈ W
def LogFormsWithPolesInOrbits (U : Subgroup X.F) : Set X.E := {m | (∃ f, X.IsFixedBySubgroup₆ V f ∧ m = X.d f / f) ∧ ∀ W, PlaceCondition X U S W → IsRegularFormAt X W m}
def HasTwoPoleForms : Prop := PlacesInDistinctOrbits X ⊤ S ∧ ∀ (U : OpenSubgroup X.F) i j (γ δ : X.F), PlacesInDistinctOrbits X U ![γ • S i, δ • S j] → ∃ m ∈ LogFormsWithPolesInOrbits X U ![γ • S i, δ • S j] U, ¬ IsRegularFormAt X (γ • S i) m
variable (o : I) (x : ℕ)
end
def IsGluedSection {p : ℕ} (X : S.CharPTower p) (G : Set X.E) (j : ℕ) (h : X.E) : Prop := ∀ W, IsPlaceTrivialOnConstants X.k W → ∀ y ∈ G, y ≠ 0 → (∀ z ∈ G, z / y ∈ W) → h / y ^ p ^ j ∈ W ∧ ∀ W' (σ : X.k ≃+* X.k), IsPlaceTrivialOnConstants X.k W' →
  (∀ z ∈ G, ∀ a, X.HasValueAtPlace₈ W (z / y) a → X.HasValueAtPlace₈ W' (z / y) (σ a)) → ∀ a, X.HasValueAtPlace₈ W (h / y ^ p ^ j) a → X.HasValueAtPlace₈ W' (h / y ^ p ^ j) (σ a)
end ProPGrothendieck.CurveTowers.W.X
