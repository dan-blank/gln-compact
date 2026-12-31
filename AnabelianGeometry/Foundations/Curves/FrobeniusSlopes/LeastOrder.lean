import AnabelianGeometry.Foundations.Curves.FrobeniusSlopes.OrderBound

noncomputable section
open scoped Classical
namespace PadicSections
namespace G
namespace FrobeniusSlopes

namespace FrobeniusSlopeData
variable {O K A Z : Type} [CommRing O] [Field K] [Algebra O K] [CommRing A] [Algebra O A] (D : FrobeniusSlopeData O K A Z)
def LeastOrderOnWindow (d : ℕ) (m : ℤ) : Prop := (∀ h ∈ D.G (d + d / Nat.log 2 d ^ 3), HasOrderAtLeast₃ D.π m (D.φ h)) ∧ ∃ h ∈ D.G (d - d / Nat.log 2 d ^ 3), ¬ HasOrderAtLeast₃ D.π (m + 1) (D.φ h)
def Rel : Prop := ∃ (b : A) (a : ℕ → A) (d₀ : ℕ), ¬ D.w ∣ b ∧ (∃ r < D.q, ¬ D.w ∣ a r) ∧ ∀ d ≥ d₀, ∀ m m' : ℤ, D.LeastOrderOnWindow d m → D.LeastOrderOnWindow (D.q * d) m' → ∃ δ, ∃ β ∈ D.G δ, δ ^ 19 ≤ d ^ 10 ∧ ¬ D.w ∣ β ∧
  ∀ r < D.q, ∀ u ∈ D.G (d + d / (2 * Nat.log 2 (D.q * d) ^ 3)), HasOrderAtLeast₃ D.π 1 (D.φ (D.F (β * b * u) * D.t ^ r) / algebraMap O K D.π ^ m' - D.φ (β * a r * u) / algebraMap O K D.π ^ m)
end FrobeniusSlopeData
end FrobeniusSlopes
end G
end PadicSections
