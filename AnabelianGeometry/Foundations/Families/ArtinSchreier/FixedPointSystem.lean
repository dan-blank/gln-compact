import Mathlib
import AnabelianGeometry.Foundations.Families.ArtinSchreier.OddPrimes

noncomputable section

namespace PadicSections
namespace G

open Matrix

abbrev ShiftScaleGroup (p : ℕ) (F : Type) [Field F] : Type := Multiplicative (ZMod p) × Fˣ

def QuadraticFixedPointCount (p : ℕ) {F : Type} [Field F] [Fintype F] (t₀ : F) (m : ℕ) (h : ShiftScaleGroup p F) : ℕ :=
  Set.ncard {P : AlgebraicClosure F × AlgebraicClosure F |
    P.2 ^ p - P.2 = P.1 ^ (2 * (Fintype.card F - 1)) +
      algebraMap F _ t₀ * P.1 ^ (Fintype.card F - 1) ∧
    algebraMap F _ (h.2 : F) * P.1 ^ (Fintype.card F ^ m) = P.1 ∧
    P.2 ^ (Fintype.card F ^ m) + ((Multiplicative.toAdd h.1).val : AlgebraicClosure F) = P.2}

def QuadraticFamilyWeight (p : ℕ) {F : Type} [Field F] (ψ χ : F → AlgebraicClosure ℚ) (h : ShiftScaleGroup p F) :
    AlgebraicClosure ℚ :=
  ψ (-((Multiplicative.toAdd h.1).val : F) / 2) * χ ((h.2⁻¹ : Fˣ) : F)

end G
end PadicSections
