import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.ConverseDefs

noncomputable section
namespace ProPGrothendieck.IR
section
variable {V R : Type} [Group V] [TopologicalSpace V] [CommRing R] [TopologicalSpace R] (ψ : V →* R)
def ContinuousTwistedCocycles : Submodule R (V → R) := Submodule.span R {c | Continuous c ∧ ∀ u v, c (u * v) = c u + ψ u * c v}
def TwistedCoboundaries : Submodule R (V → R) := Submodule.span R {fun u => ψ u - 1}
end
section
variable (p : ℕ) [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] (G : Set (Q → Q)) (O : Subgroup Q)
def HomologyTrivialStabilizer₂ : Set (O → O) := {k | (∃ c ∈ G, ∀ y, (k y : Q) = c y) ∧ ∀ l : O →* Multiplicative ℤ_[p], Continuous l → ∀ y, l (k y) = l y}
def ActsIrreduciblyOnLayer : Prop := ∃ ψ : O →* ℂ_[p], Continuous ψ ∧ ψ ≠ 1 ∧ ∀ W, TwistedCoboundaries ψ ≤ W → W ≤ ContinuousTwistedCocycles ψ → (∀ k ∈ HomologyTrivialStabilizer₂ p G O, ∀ c ∈ W, c ∘ k ∈ W) → W = TwistedCoboundaries ψ ∨ W = ContinuousTwistedCocycles ψ
def IrreducibleOnCofinalLayers : Prop := ∀ U : OpenSubgroup Q, ∃ O ≤ U, (∀ k : MulAut Q, Continuous k → ∀ y ∈ O, k y ∈ O) ∧ ActsIrreduciblyOnLayer p G O.toSubgroup
end
end ProPGrothendieck.IR
