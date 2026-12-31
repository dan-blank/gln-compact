import AnabelianGeometry.Foundations.FieldTheory.GaussJacobiSums.PolynomialCharacter

noncomputable section

namespace PadicSections
namespace G
namespace HasseDavenportLift

open Polynomial Finset UniqueFactorizationMonoid

variable {F R : Type} [Field F] [CommRing R]

abbrev MonicIrreducible (F : Type) [Field F] := {P : F[X] // P.Monic ∧ Irreducible P}

def Phi (D : MonicIrreducible F →₀ ℕ) : F[X] := D.prod fun x k => x.1 ^ k

end HasseDavenportLift
end G
end PadicSections
