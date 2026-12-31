import Motives.Weights.Statement
import Motives.AbelianVarieties.ArithmeticSquare.Galois.CharacterCoefficient

noncomputable section
namespace Weights
open Weights.Statement

variable (ℓ : ℕ) [Fact ℓ.Prime]

def cyc : AbsoluteGaloisGroupOfRationals →* ℤ_[ℓ] :=
  (Units.coeHom _).comp ((cyclotomicCharacter (AlgebraicClosure ℚ) ℓ).comp
    (MulSemiringAction.toRingAut AbsoluteGaloisGroupOfRationals (AlgebraicClosure ℚ)))

end Weights
