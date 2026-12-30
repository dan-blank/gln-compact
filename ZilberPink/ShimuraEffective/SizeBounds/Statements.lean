import ZilberPink.ShimuraEffective.SizeBounds.Defs

set_option autoImplicit false
noncomputable section
namespace ShimuraEffective.K
open MvPolynomial Matrix Filter

def ForAllBoundedCoordTypes (K : Type) [Field K] (P : ∀ (α β : Type) [FiniteCoordinates₂ K α] [FiniteCoordinates₂ K β], ℕ → Prop) : Prop :=
  ∀ (α β : Type) [FiniteCoordinates₂ K α] [FiniteCoordinates₂ K β] (R : ℕ), Big R → cd K α ≤ R → cd K β ≤ R → P α β R

def PolynomialMapSizeClosure (K : Type) [Field K] : Prop := ForAllBoundedCoordTypes K fun α β _ _ R => Pol K R (id : α → α) ∧ Pol K R (Prod.fst : α × β → α) ∧
  Pol K R (Prod.snd : α × β → β) ∧ (∀ b : β, Als K R b → Pol K R fun _ : α => b) ∧
  (∀ (γ : Type) [FiniteCoordinates₂ K γ] (f : α → β) (g : β → γ), Pol K R f → Pol K R g → Pol K (A 1 R) (g ∘ f)) ∧
  (∀ (ι : Type) (s : Finset ι) (f : ι → α → K), s.card ≤ R → (∀ i ∈ s, Pol K R (f i)) →
    Pol K (A 1 R) (fun a => ∑ i ∈ s, f i a) ∧ Pol K (A 1 R) fun a => ∏ i ∈ s, f i a) ∧
  ∀ (T : FieldRelationFamily K) (f : α → β) S, Pol K R f → Dfn T R S → Dfn T (A 1 R) fun w a => S w (f a)
end ShimuraEffective.K
