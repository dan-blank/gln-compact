import AnabelianGeometry.ProPGrothendieckConjecture.Statement

noncomputable section
namespace ProPGrothendieck
namespace FinitelyGeneratedFields
open Polynomial IntermediateField
section
variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
def In (V : ValuationSubring Ω) (g : Ω → Ω) : Prop := ∀ x ∈ V, V.valuation (g x - x) < 1
end
def IsFinitelyGeneratedField (K : Type) [Field K] : Prop := ∃ s : Finset K, Subfield.closure (s : Set K) = ⊤
def ForallFieldExtensions₂ (T : ∀ (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω], Prop) : Prop := ∀ (F Ω : Type) [Field F] [CharZero F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω], T F Ω
def PlaceExtensionsConjugate : Prop := ForallFieldExtensions₂ fun F Ω _ _ _ => ∀ V W : ValuationSubring Ω, (V.comap (algebraMap F Ω) = W.comap (algebraMap F Ω) → ∃ g : Ω ≃ₐ[F] Ω, ∀ x, g x ∈ W ↔ x ∈ V) ∧
  ∀ g : Ω ≃ₐ[F] Ω, (∀ x, g x ∈ V ↔ x ∈ V) → ∀ x, V.valuation (g x) = V.valuation x
def KummerResolvents : Prop := ForallFieldExtensions₂ fun F Ω _ _ _ => ∀ (H : Subgroup (Ω ≃ₐ[F] Ω)) (κ : H →* Ωˣ), IsLocallyConstant κ → (∀ g h : H, g.1 (κ h) = κ h) → ∃ r ≠ 0, ∀ g : H, g.1 r = κ g * r
def TM : Prop := ∀ (Ω : Type) [Field Ω] (V : ValuationSubring Ω) (g σ : Ω ≃+* Ω) (n : ℕ) (r a b : Ω), V.valuation n = 1 → In V g → (∀ x, V.valuation (σ x) = V.valuation x) →
  (a ^ n = 1 → g a = a) ∧ (r ≠ 0 → a ^ n = 1 → b ^ n = 1 → g r = a * r → σ (g (σ.symm r)) = b * r → b = σ a)
def FiniteCharactersSeePrincipalUnits : Prop := ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (u : ℤ_[p]ˣ), p ≠ 2 → u ^ (p - 1) ≠ 1 → (∀ n ≠ 0, u ^ n ≠ 1) ∧
  ∃ (m : ℕ) (κ : ℤ_[p]ˣ →* Ωˣ), IsLocallyConstant κ ∧ κ ^ p ^ m = 1 ∧ κ u ≠ 1
end FinitelyGeneratedFields
end ProPGrothendieck
