import Functoriality.SmallRank.Statements.SerreFontaineMazur.OrdinaryLevelPrimeToP
open NumberField IsDedekindDomain Filter
open scoped Pointwise
noncomputable section
namespace TotallyRealModularity
variable {F : Type} [Field F] [NumberField F] {p : ℕ} (r : Γ F →* GL (Fin 2) (ZMod p)) (P : Ideal (𝓞 (AlgebraicClosure F)))
def Inert (σ : Γ F) : Prop := ∀ x : 𝓞 (AlgebraicClosure F), σ • x - x ∈ P
def IsPeuRamifieeOnInertia : Prop := ∃ (X : GL (Fin 2) (ZMod p)) (ζ y : 𝓞 (AlgebraicClosure F)), IsPrimitiveRoot ζ p ∧ y ∉ P ∧
  ∀ σ : Γ F, Inert P σ → ∃ κ : ℕ, σ • y = ζ ^ κ * y ∧ (X * r σ * X⁻¹).val = !![(r σ).val.det, (κ : ZMod p); 0, 1]
def HasLevelTwoFundamentalCharacters : Prop := ∃ π : 𝓞 (AlgebraicClosure F), π ^ (p ^ 2 - 1) = p ∧ ∀ σ : Γ F, Inert P σ →
  ∀ ω : 𝓞 (AlgebraicClosure F), σ • π = ω * π → ((r σ).val.trace.val : 𝓞 (AlgebraicClosure F)) - (ω + ω ^ p) ∈ P
end TotallyRealModularity
