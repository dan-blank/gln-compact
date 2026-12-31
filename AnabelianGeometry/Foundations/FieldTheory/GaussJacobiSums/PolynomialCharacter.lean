import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace HasseDavenportLift

open Polynomial Finset

variable {F R : Type} [Field F] [CommRing R]

def lam (χ : MulChar F R) (ψ : AddChar F R) (f : F[X]) : R :=
  ψ (-(f.nextCoeff)) * χ ((-1) ^ f.natDegree * f.coeff 0)

theorem lam_one (χ : MulChar F R) (ψ : AddChar F R) : lam χ ψ 1 = 1 := by
  simp [lam, nextCoeff]

end HasseDavenportLift
end G
end PadicSections
