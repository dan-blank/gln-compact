import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part11

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.H
open IntermediateField ProPGrothendieck.CurveTowers.S Filter
open scoped Pointwise
section
variable {p : ℕ} (X : S.CharPTower p) (V : Subgroup X.F)
def IsUnramifiedOrdinaryGenusOne : Prop := (∀ c : X.k, ∃ n ≠ 0, c ^ p ^ n = c) ∧ (∀ U : OpenSubgroup X.F, ∃ e, U.toSubgroup.index = p ^ e) ∧ (∀ a : X.E, IsOpen {γ : X.F | γ • a = a}) ∧ X.IsFixedBySubgroup₆ ⊤ X.x ∧ X.d X.x = 1 ∧ (∀ (γ : X.F) a, X.d (γ • a) = γ • X.d a) ∧
  (∃ L : IntermediateField X.k⟮X.x⟯ X.E, FiniteDimensional X.k⟮X.x⟯ L ∧ ∀ a, a ∈ L ↔ X.IsFixedBySubgroup₆ ⊤ a) ∧ (∀ (W : ValuationSubring X.E) (γ : X.F), IsPlaceTrivialOnConstants X.k W → γ • W = W → γ = 1) ∧ ∀ U : OpenSubgroup X.F,
    Nat.card {l : U.toSubgroup →* Multiplicative (ZMod p) // IsLocallyConstant l} = p ∧ ∀ (a : Fin 2 → X.E) (j : ℕ), (∀ i, X.x ^ j * a i ∈ X.B U X.x) → ∃ c : Fin 2 → X.k, c ≠ 0 ∧ ∑ i, c i • a i ∈ X.B U X.x + X.B U X.x⁻¹
def HasOrderAt₂ (W : ValuationSubring X.E) (a : X.E) (n : ℤ) : Prop := ∀ s, X.IsParameterAtPlace W s → W.valuation a = W.valuation s ^ n
variable {I : Type} (S : I → ValuationSubring X.E)
def PlacesInDistinctOrbits : Prop := ∀ i, IsPlaceTrivialOnConstants X.k (S i) ∧ ∀ j, ∀ γ ∈ V, γ • S i = S j → i = j
def PlaceCondition (W : ValuationSubring X.E) : Prop := IsPlaceTrivialOnConstants X.k W ∧ ∀ i, ∀ γ ∈ V, γ • S i ≠ W
def HasDivisor₂ (d : I → ℤ) (a : X.E) : Prop := X.IsFixedBySubgroup₆ V a ∧ (∀ i, HasOrderAt₂ X (S i) a (d i)) ∧ ∀ W, PlaceCondition X V S W → W.valuation a = 1
def DivisorSectionSpace (d : I → ℤ) : Submodule X.k X.E := Submodule.span _ {a | X.IsFixedBySubgroup₆ V a ∧ (∀ i s, X.IsParameterAtPlace (S i) s → a * s ^ d i ∈ S i) ∧ ∀ W, PlaceCondition X V S W → a ∈ W}
def Lo (U : Subgroup X.F) (t : X.E) : Set X.E := {z | (∃ f, X.IsFixedBySubgroup₆ V f ∧ z * t = X.d f / f) ∧ ∀ W, PlaceCondition X U S W → z ∈ W}
def IsLevelMapOver (σ : X.k ≃+* X.k) (β : X.E → X.E) : Prop := Set.BijOn β {a | X.IsFixedBySubgroup₆ V a} {a | X.IsFixedBySubgroup₆ V a} ∧ (∀ c, β (algebraMap _ _ c) = algebraMap _ _ (σ c)) ∧ ∀ a b, X.IsFixedBySubgroup₆ V a → X.IsFixedBySubgroup₆ V b → β (a + b) = β a + β b ∧ β (a * b) = β a * β b
def HasTwoPoles (t : X.E) (W W' : ValuationSubring X.E) (z : X.E) : Prop := z ∈ Lo X V ![W, W'] V t ∧ z ∉ W
def TowerRootsFormsAndMaps (t : X.E) : Prop := PlacesInDistinctOrbits X ⊤ S ∧ (∀ j, ∃ f, X.IsFixedBySubgroup₆ ⊤ f ∧ t = X.d f / f ∧ ∀ W, IsPlaceTrivialOnConstants X.k W → ∃ n : ℤ, HasOrderAt₂ X W f (p ^ j * n)) ∧ (∀ (U : OpenSubgroup X.F) i j (γ δ : X.F), PlacesInDistinctOrbits X U ![γ • S i, δ • S j] → ∃ z, HasTwoPoles X U t (γ • S i) (δ • S j) z) ∧
  ∃ f ≠ 0, ∀ c : X.k, (∀ σ β, IsLevelMapOver X ⊥ σ β → (∀ (γ : X.F) a, β (γ • a) = γ • β a) → (∀ i a, β a ∈ S i ↔ a ∈ S i) → β t * X.d (β X.x) = t → σ c = c) → ∃ s, c ^ p ^ (f * p ^ s) = c
end
def ForAllCurvesWithFunction (T : ∀ (p : ℕ) (X : S.CharPTower p), X.E → Prop) : Prop := ∀ (p : ℕ) (X : S.CharPTower p) t, p.Prime → p ≠ 2 → IsUnramifiedOrdinaryGenusOne X → t ∈ X.M ⊤ → t ≠ 0 → T p X t
def ForAllCurvesWithPlaces (T : ∀ (p : ℕ) (X : S.CharPTower p) (r : ℕ), X.E → (Fin (r + 1) → ValuationSubring X.E) → Prop) : Prop := ForAllCurvesWithFunction fun p X t => ∀ r S, TowerRootsFormsAndMaps X S t → T p X r t S
def L0 : Prop := ForAllCurvesWithFunction fun _ X t => (∀ W, IsPlaceTrivialOnConstants X.k W → (∃ s, X.IsParameterAtPlace W s) ∧ (∀ s, X.IsParameterAtPlace W s → W.valuation (t / X.d s) = 1) ∧ (∀ a ∈ W, ∃ c, X.HasValueAtPlace₈ W a c) ∧ (∀ a ≠ 0, ∃ n, HasOrderAt₂ X W a n) ∧ ∀ a b, b ≠ 0 → ∃ a', X.IsFixedBySubgroup₆ ⊤ a' ∧ (a - a') / b ∈ W) ∧
  (∀ a, (∀ W, IsPlaceTrivialOnConstants X.k W → a ∈ W) → ∃ c, a = algebraMap X.k X.E c) ∧ (∃ γ : X.F, Dense (Subgroup.zpowers γ : Set X.F)) ∧ ∀ V : OpenSubgroup X.F, (∀ a ≠ 0, X.IsFixedBySubgroup₆ V a → ∃ (n : ℕ) (S : Fin n → _) (d : _), PlacesInDistinctOrbits X V S ∧ HasDivisor₂ X V S d a) ∧
    ∀ n (S : Fin n → _) d, PlacesInDistinctOrbits X V S → (∀ a, HasDivisor₂ X V S d a → ∑ i, d i = 0) ∧ (0 < ∑ i, d i → Module.finrank X.k (DivisorSectionSpace X V S d) = ∑ i, d i)
end ProPGrothendieck.CurveTowers.A.H
