import AnabelianGeometry.ProPGrothendieckConjecture.KummerCharacters.Statements

noncomputable section
namespace ProPGrothendieck.KummerCharacters₂.E
open Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles Module Filter Topology
open scoped Pointwise
section
variable (p : ℕ) [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
variable {p}
def Km (κ : Ω → (Ω ≃ₐ[ℚ] Ω) → ℤ_[p]) : Prop := ∀ k, ∃ ζ : Ω, IsPrimitiveRoot ζ (p ^ k) ∧ ∀ (ρ : Ω) g, ρ ≠ 0 → cy p ℚ Ω g = 1 → g (ρ ^ p ^ k) = ρ ^ p ^ k →
  g ρ = ζ ^ (PadicInt.toZModPow k (κ (ρ ^ p ^ k) g)).val * ρ
end
end ProPGrothendieck.KummerCharacters₂.E
