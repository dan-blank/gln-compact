import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.GaloisModule.MatrixLogarithm
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.GaloisModule.CyclotomicFrobenius

noncomputable section

open Polynomial

namespace PadicSections
namespace H

open PadicSections.B

def KummerDeckAutomorphism : Prop :=
  ∀ (F : Type) [Field F] (n : ℕ) (a ζ : F), 0 < n → Irreducible (X ^ n - C a) →
    IsPrimitiveRoot ζ n →
    ∃ σ : AdjoinRoot (X ^ n - C a) ≃ₐ[F] AdjoinRoot (X ^ n - C a),
      σ (AdjoinRoot.root _) = algebraMap F _ ζ * AdjoinRoot.root _ ∧ orderOf σ = n

end H
end PadicSections
