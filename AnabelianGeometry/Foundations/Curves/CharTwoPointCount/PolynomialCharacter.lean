import Mathlib
import AnabelianGeometry.Foundations.Curves.ArtinSchreierCharTwo.Statements
import AnabelianGeometry.Foundations.FieldTheory.CharacterSums.Multiplicativity

noncomputable section

open Polynomial

namespace PadicSections
namespace G

def KloostermanPolyCharacter {F : Type} [Field F] (ψ χ : F → AlgebraicClosure ℚ) (t : F) (f : F[X]) :
    AlgebraicClosure ℚ :=
  ψ (-(if 1 ≤ f.natDegree then f.coeff (f.natDegree - 1) else 0) - t * (f.coeff 1 / f.coeff 0)) *
    χ ((-1) ^ f.natDegree * f.coeff 0)

namespace KloostermanPolyCharacter

variable {F : Type} [Field F]

lemma lam_eq (ψ χ : F → AlgebraicClosure ℚ) (t : F) (f : F[X]) :
    KloostermanPolyCharacter ψ χ t f = ψ (-f.reverse.coeff 1 - t * (f.coeff 1 / f.coeff 0)) *
      χ ((-1) ^ f.natDegree * f.coeff 0) := by
  unfold KloostermanPolyCharacter
  rw [QuadraticPolyCharacterMul.a1_eq]

end KloostermanPolyCharacter

theorem kloostermanPolyCharacter_one {F : Type} [Field F] {ψ χ : F → AlgebraicClosure ℚ} (t : F)
    (h0 : ψ 0 = 1) (c1 : χ 1 = 1) : KloostermanPolyCharacter ψ χ t 1 = 1 := by
  unfold KloostermanPolyCharacter
  simp [h0, c1, Polynomial.coeff_one]

end G
end PadicSections
