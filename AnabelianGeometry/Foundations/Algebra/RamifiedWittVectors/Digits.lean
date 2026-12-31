import Mathlib
import AnabelianGeometry.Foundations.Valuations.OrderBounds.AtPoint

namespace PadicSections.G.RamifiedWittVectors

noncomputable section

open PadicSections.G.OrderBoundAtPoint TensorProduct

variable (p : ℕ) [Fact p.Prime] (E : Polynomial ℤ)
abbrev RamifiedWittVector (k : Type) [CommRing k] : Type := WittVector p k ⊗[ℤ] AdjoinRoot E
def pw (k : Type) [CommRing k] : RamifiedWittVector p E k := (1 : WittVector p k) ⊗ₜ[ℤ] AdjoinRoot.root E
def tc {k : Type} [CommRing k] (a : k) : RamifiedWittVector p E k := WittVector.teichmuller p a ⊗ₜ[ℤ] (1 : AdjoinRoot E)
variable {Ω : Type} [Field Ω] [CharP Ω p]
def IsPBasis₂ (F : Subfield Ω) (y : Ω) : Prop := y ∈ F ∧ ∀ x ∈ F, ∃! c : Fin p → F, x = ∑ i, ((c i : F) : Ω) ^ p * y ^ (i : ℕ)
def IsUniformiserOfSubfield (F : Subfield Ω) (w : ValuationSubring Ω) (t : Ω) : Prop :=
  t ∈ F ∧ t ≠ 0 ∧ w.valuation t < 1 ∧ ∀ x ∈ F, x ≠ 0 → ∃ m : ℤ, w.valuation x = w.valuation t ^ m
end

end PadicSections.G.RamifiedWittVectors
