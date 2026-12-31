import AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupStatement

noncomputable section
namespace ProPGrothendieck.HigherDimensionalSources
open IntermediateField Polynomial
section
variable {K Ω Ω0 : Type} [Field K] [Field Ω] [Algebra K Ω] [Field Ω0] [Algebra K Ω0]
def IsResidueData (L : IntermediateField K Ω) (V : ValuationSubring Ω) (r : V →+* Ω0) (L0 : IntermediateField K Ω0) : Prop := Function.Surjective r ∧
  (∀ c, ∃ h, r ⟨algebraMap K Ω c, h⟩ = algebraMap K Ω0 c) ∧ ∀ y, y ∈ L0 ↔ ∃ z : V, (z : Ω) ∈ L ∧ r z = y
end
def ExistsDivisorStayingPrime : Prop := ∀ (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (L : IntermediateField K Ω) [Algebra.IsAlgebraic L Ω]
  (A : Finset Ω) (n : ℕ), L.FG → Algebra.trdeg K L = (n + 2 : ℕ) → ∃ (V : ValuationSubring Ω) (Ω0 : Type) (_ : Field Ω0) (_ : Algebra K Ω0) (r : V →+* Ω0)
    (L0 : IntermediateField K Ω0), IsResidueData L V r L0 ∧ (A : Set Ω) ⊆ V ∧ L0.FG ∧ Algebra.trdeg K L0 = (n + 1 : ℕ) ∧
    ∀ W : ValuationSubring Ω, (∀ z ∈ L, z ∈ W ↔ z ∈ V) → ∀ z ∈ L ⊔ algebraicClosure K Ω ⊔ adjoin K (A : Set Ω), z ∈ W ↔ z ∈ V
def DecompositionGroupSurjective : Prop := ∀ (K Ω Ω0 : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Field Ω0] [Algebra K Ω0] (L : IntermediateField K Ω)
  [Algebra.IsAlgebraic L Ω] (V : ValuationSubring Ω) (r : V →+* Ω0) (L0 : IntermediateField K Ω0), IsResidueData L V r L0 → IsAlgClosed Ω0 ∧ Algebra.IsAlgebraic L0 Ω0 ∧
  ∃ (D : Subgroup (Ω ≃ₐ[L] Ω)) (q : D →* (Ω0 ≃ₐ[L0] Ω0)) (e : algebraicClosure K Ω0 ≃ₐ[K] algebraicClosure K Ω), (∀ s, s ∈ D ↔ ∀ z, s z ∈ V ↔ z ∈ V) ∧
    IsClosed (D : Set (Ω ≃ₐ[L] Ω)) ∧ Continuous q ∧ Function.Surjective q ∧ (∀ (s : D) (z z' : V), (z' : Ω) = s.1 z → r z' = q s (r z)) ∧
    ∀ x, ∃ h, r ⟨e x, h⟩ = x
def HasVarietySource {K k E : Type} [Field K] [Field k] [Algebra K k] [Group E] [TopologicalSpace E] (π : E →* (k ≃ₐ[K] k)) (R : Subgroup E) (n : ℕ) : Prop :=
  ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra K Ω) (_ : IsAlgClosed Ω) (L : IntermediateField K Ω) (_ : Algebra.IsAlgebraic L Ω) (A : Finset Ω)
    (e : algebraicClosure K Ω ≃ₐ[K] k) (φ : (Ω ≃ₐ[L] Ω) →* E), L = adjoin K (A : Set Ω) ∧ Algebra.trdeg K L = n ∧ Continuous φ ∧ φ.range = R ∧
    (∀ (s : Ω ≃ₐ[L] Ω) (x y : algebraicClosure K Ω), (y : Ω) = s x → e y = π (φ s) (e x)) ∧
    ∀ V : ValuationSubring Ω, (∀ c, algebraMap K Ω c ∈ V) → (A : Set Ω) ⊆ V → ∀ s : Ω ≃ₐ[L] Ω, (∀ x ∈ V, V.valuation (s x - x) < 1) → φ s = 1
end ProPGrothendieck.HigherDimensionalSources
