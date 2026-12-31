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
def pe (z : Z) : ℕ := Function.minimalPeriod D.fr z
def Lw : Prop := ∀ M : ℕ, ∃ n₀, ∀ n ≥ n₀, ∀ d, ∀ h ∈ D.G d, d ^ 100 ≤ D.q ^ (88 * n) → (∀ z ∈ D.low, D.pe z ≤ n → D.ev z h = 0) → HasOrderAtLeast₃ D.π M (D.φ h)
end FrobeniusSlopeData
end FrobeniusSlopes
end G
end PadicSections
