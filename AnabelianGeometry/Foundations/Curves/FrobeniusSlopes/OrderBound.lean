import Mathlib

noncomputable section
open scoped Classical
namespace PadicSections
namespace G
namespace FrobeniusSlopes

def HasOrderAtLeast₃ {O K : Type} [CommRing O] [Field K] [Algebra O K] (π : O) (x : ℚ) (y : K) : Prop := ∃ o : O, y = algebraMap O K π ^ ⌊x⌋ * algebraMap O K o
structure FrobeniusSlopeData (O K A Z : Type) [CommRing O] [Field K] [Algebra O K] [CommRing A] [Algebra O A] where
  (π : O) (p f C c n : ℕ) (ε s : ℚ) (G : ℕ → Submodule O A) (F : A →ₐ[O] A) (t : A) (fr : Z ≃ Z) (ev : Z → (A →ₐ[O] O)) (ea eb : Fin n → A) (φ : A →ₗ[O] K) (κ : ℕ → K) (low : Set Z)
namespace FrobeniusSlopeData
variable {O K A Z : Type} [CommRing O] [Field K] [Algebra O K] [CommRing A] [Algebra O A] (D : FrobeniusSlopeData O K A Z)
def q : ℕ := D.p ^ D.f
def w : A := algebraMap O A D.π
def HasLinearDegreeGrowth (c d : ℕ) (h : A) : Prop := ∀ m : ℕ, ∃ g ∈ D.G (d + c * m), D.w ^ m ∣ h - g
def dg (d : ℕ) (h : A) : Prop := ∃ g ∈ D.G d, D.w ∣ h - g
def pe (z : Z) : ℕ := Function.minimalPeriod D.fr z
def FrobeniusInterpolationSum (j r : ℕ) (z : Z) (u : A) : K := ∑ i ∈ Finset.range (D.c + 1), D.κ i * D.φ (D.F^[j - i + 1] (u * ∏ i' ∈ (Finset.range (D.c + 1)).erase i, (D.t - algebraMap O A (D.ev z D.t ^ D.q ^ (j - i')))) *
  D.F ((∑ b ∈ Finset.range (D.q ^ (j - i)), D.ev z D.t ^ b • D.t ^ (D.q ^ (j - i) - 1 - b)) * ∑ x, D.ev z (D.eb x) • D.ea x) * D.t ^ r)
def Lw : Prop := ∀ M : ℕ, ∃ n₀, ∀ n ≥ n₀, ∀ d, ∀ h ∈ D.G d, d ^ 100 ≤ D.q ^ (88 * n) → (∀ z ∈ D.low, D.pe z ≤ n → D.ev z h = 0) → HasOrderAtLeast₃ D.π M (D.φ h)
def R1 : Prop := ∃ (T : Finset Z) (j₀ : ℕ), ∀ j ≥ j₀, ∀ z ∈ D.low, z ∉ T → 7 * D.pe z ≤ 10 * j → ∃ (g : ℕ → K) (g' : A → K), ∀ r < D.q, ∀ u ∈ D.G (D.q ^ j), HasOrderAtLeast₃ D.π (D.s * j) (D.FrobeniusInterpolationSum j r z u - g r * g' u)
end FrobeniusSlopeData
end FrobeniusSlopes
end G
end PadicSections
