import Mathlib

noncomputable section
namespace ProPGrothendieck.CurveTowers.U.W
open WeierstrassCurve WeierstrassCurve.Affine Polynomial Classical
variable {F : Type} [Field F]
abbrev affineCurveOfCoefficients (b c : F) : Affine F := ⟨0, b, 0, c, 0⟩
variable {b c X Y X' Y' : F} {P Q R : (affineCurveOfCoefficients b c).Point}
variable [CharZero F]
end ProPGrothendieck.CurveTowers.U.W
