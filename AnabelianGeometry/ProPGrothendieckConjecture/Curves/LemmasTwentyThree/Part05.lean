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
def IsDualToPair (A B : ValuationSubring X.E) (m : X.E) : Prop := ∀ W s, X.IsParameterAtPlace W s → PlaceCondition X V ![A, B] W → ∃ f : PowerSeries X.k, (∀ N, (m / X.d s - Polynomial.aeval s (trunc N f)) / s ^ N ∈ W) ∧
  ∀ n φ c a b, X.HasPolarPartOnOrbit V W (s⁻¹ ^ (n + 1)) φ c → X.HasValueAtPlace₈ A φ a → X.HasValueAtPlace₈ B φ b → a - b = coeff n f
def AreGluedPlaces (σ : X.k ≃+* X.k) (W W' : ValuationSubring X.E) : Prop := PlaceCondition X ⊤ S W ∧ PlaceCondition X ⊤ S W' ∧ ∃ s s', ∃ c ≠ 0, X.IsParameterAtPlace W s ∧ X.IsParameterAtPlace W' s' ∧ ∀ m ∈ LogFormsWithPolesInOrbits X V S ⊤, ∀ a, X.HasValueAtPlace₈ W (m / X.d s) a → X.HasValueAtPlace₈ W' (m / X.d s') (c * σ a)
variable (o : I) (x : ℕ)
end
def IsGluedSection {p : ℕ} (X : S.CharPTower p) (G : Set X.E) (j : ℕ) (h : X.E) : Prop := ∀ W, IsPlaceTrivialOnConstants X.k W → ∀ y ∈ G, y ≠ 0 → (∀ z ∈ G, z / y ∈ W) → h / y ^ p ^ j ∈ W ∧ ∀ W' (σ : X.k ≃+* X.k), IsPlaceTrivialOnConstants X.k W' →
  (∀ z ∈ G, ∀ a, X.HasValueAtPlace₈ W (z / y) a → X.HasValueAtPlace₈ W' (z / y) (σ a)) → ∀ a, X.HasValueAtPlace₈ W (h / y ^ p ^ j) a → X.HasValueAtPlace₈ W' (h / y ^ p ^ j) (σ a)
def X8 : Prop := S.ForAllCurvesWithLayer fun p X V => V.toSubgroup.Normal → ∀ (G G' : Set X.E) h j k, G.Finite → G'.Finite → (∀ y ∈ G, X.IsFixedBySubgroup₆ V y ∧ ∀ γ : X.F, γ • y ∈ G) → (∃ y ∈ G, ∃ z ∈ G, Transcendental X.k (y / z)) → X.IsFixedBySubgroup₆ ⊤ h → IsGluedSection X G j h → (∀ z ∈ G', IsGluedSection X G k z) →
  (∀ W, IsPlaceTrivialOnConstants X.k W → ∀ y ∈ G, y ≠ 0 → (∀ z ∈ G, z / y ∈ W) → W.valuation (h / y ^ p ^ j) = 1 → (∃ z ∈ G', W.valuation (z / y ^ p ^ k) = 1) ∧ ∀ γ : X.F, (∀ z ∈ G, W.valuation ((γ • z - z) / y) < 1) → γ ∈ V) →
  ∃ c, ∀ᶠ a in atTop, ∃ P ∈ AddSubgroup.closure {y | ∃ z ∈ G', ∃ u : Fin (p ^ (j + a) - p ^ (k + c)) → X.E, (∀ i, u i ∈ G) ∧ y = z ^ p ^ c * ∏ i, u i}, h ^ p ^ a = ∑ᶠ q : X.F ⧸ V.toSubgroup, q.out • P
end ProPGrothendieck.CurveTowers.W.X
