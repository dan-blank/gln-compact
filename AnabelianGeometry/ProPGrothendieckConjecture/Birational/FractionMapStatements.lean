import AnabelianGeometry.ProPGrothendieckConjecture.Birational.CoveringOfThricePuncturedLine
import AnabelianGeometry.ProPGrothendieckConjecture.Birational.LineAutomorphismStatements

noncomputable section
namespace ProPGrothendieck.Birational₂
open IntermediateField
def ConstantFixingEndomorphisms (T : Type) [Field T] : Submonoid (T →+* T) := ⟨⟨{μ | FixesAlgebraicNumbers μ}, fun a b z h => (congrArg _ (b z h)).trans (a z h)⟩, fun _ _ => rfl⟩
abbrev Bd.A (X : Bd) := X.Ω ≃ₐ[X.kb] X.Ω
def W0 : Prop := ∀ X : Bd, IsGalois X.F X.T ∧ (∀ z : X.Ω, (IsAlgebraic ℤ z ↔ z ∈ X.kb) ∧ (IsAlgebraic ℤ z → z ∈ X.T)) ∧ Countable X.Ω ∧ ∀ μ : ConstantFixingEndomorphisms X.T, (∃ φ : X.A, ∀ z : X.T, φ z = μ.1 z) ∧
  ∃ (U : OpenSubgroup X.P) (r : U →* X.P), Continuous r ∧ IsOpenMap r ∧ ∀ g z, μ.1 (r g z) = g.1 (μ.1 z)
def IsFractionMap {X Y : Bd} (B : ConstantFixingEndomorphisms X.T ≃* ConstantFixingEndomorphisms Y.T) (A : X.A ≃* Y.A) : Prop := ∀ μ ν : ConstantFixingEndomorphisms X.T, ∀ ψ φ : X.A, (∀ z : X.T, φ z = ν.1 z ∧ φ (ψ z) = μ.1 z) → ∃ φ' : Y.A, ∀ z : Y.T, φ' z = (B ν).1 z ∧ φ' (A ψ z) = (B μ).1 z
end ProPGrothendieck.Birational₂
