import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.OpenSubgroupRepresentation
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.CharactersOfOrderP

noncomputable section
namespace ProPGrothendieck.IR.LogKillsPowerClasses
open scoped commutatorElement
structure LayerPushforwardData (p : ℕ) [Fact p.Prime] (V W N J : Type) [Group V] [TopologicalSpace V] [Group W] [TopologicalSpace W] [Group N] [Fintype J] where
  φ : V →* W
  a : N →* MulAut V
  b : N →* MulAut W
  M : Subgroup N
  y : J → V
  γ : J → MulAut W
  con : Continuous φ ∧ Function.Surjective φ ∧ ∀ u, Continuous (b u) ∧ ∀ v, φ (a u v) = b u (φ v)
  sum : ∀ (R : Type) [CommRing R] (l : V → R), (∀ s t, l (s * t) = l s + l t) → ∑ j, l (y j) = 0
  per : ∀ u, ∃ σ : Equiv.Perm J, ∀ j, IsConj (y (σ j)) (a u (y j))
  fix : ∀ u ∈ M, ∀ j, φ (y j) = 1 → IsConj (y j) (a u (y j))
  des : ∀ θ : W →* ℂ_[p], ∀ m ∈ ContinuousTwistedCocycles (θ.comp φ), (∀ j, φ (y j) = 1 → m (y j) = 0) → ∃ z ∈ ContinuousTwistedCocycles θ, m = z ∘ φ
  push : ∀ s t : W, ∃ u, b u = 1 ∧ ∀ j, φ (y j) = 1 → ∃ w, φ w = γ j ⁅s, t⁆ ∧ a u (y j) = w * y j * w⁻¹
  dir : ∃ l : V →* Multiplicative ℤ_[p], Continuous l ∧ ∀ j, φ (y j) = 1 → l (y j) ≠ 1
def LayerPushforwardData.IsGeneralCharacter {p : ℕ} [Fact p.Prime] {V W N J : Type} [Group V] [TopologicalSpace V] [Group W] [TopologicalSpace W] [Group N] [Fintype J] (Z : LayerPushforwardData p V W N J) (ψ : W →* ℂ_[p]) : Prop :=
  Continuous ψ ∧ ψ ≠ 1 ∧ 2 ≤ Module.finrank ℂ_[p] (TwistedFirstCohomology ψ) ∧ (∀ S, TwistedCoboundaries ψ ≤ S → S ≤ ContinuousTwistedCocycles ψ → (∀ k ∈ (Z.b ·) '' (Z.M : Set N), ∀ c ∈ S, c ∘ k ∈ S) → S = TwistedCoboundaries ψ ∨ S = ContinuousTwistedCocycles ψ) ∧
    ∀ j, (ψ (Z.φ (Z.y j)) = 1 → Z.φ (Z.y j) = 1) ∧ ∀ i, Z.φ (Z.y i) = 1 → Z.φ (Z.y j) = 1 → ψ ∘ Z.γ i = ψ ∘ Z.γ j → i = j
end ProPGrothendieck.IR.LogKillsPowerClasses
