import Mathlib
import AnabelianGeometry.Foundations.Curves.ArtinSchreierCharTwo.Statements
import AnabelianGeometry.Foundations.Families.ArtinSchreier.FixedPointSystem

noncomputable section

namespace PadicSections
namespace G

def KloostermanFixedPointCount {F : Type} [Field F] [Fintype F] (a₀ : F) (m : ℕ) (h : ShiftScaleGroup 2 F) : ℕ :=
  Set.ncard {P : AlgebraicClosure F × AlgebraicClosure F | P.1 ≠ 0 ∧
    P.2 ^ 2 + P.2 = P.1 ^ 21 + (algebraMap F _ a₀ / P.1) ^ 21 ∧
    algebraMap F _ ((h.2 : F) ^ 3) * P.1 ^ (Fintype.card F ^ m) = P.1 ∧
    P.2 ^ (Fintype.card F ^ m) + ((Multiplicative.toAdd h.1).val : AlgebraicClosure F) = P.2}

def KloostermanWeight {F : Type} [Field F] (χ : F → AlgebraicClosure ℚ) (h : ShiftScaleGroup 2 F) :
    AlgebraicClosure ℚ :=
  (-1) ^ (Multiplicative.toAdd h.1).val * χ ((h.2⁻¹ : Fˣ) : F)

end G
end PadicSections
