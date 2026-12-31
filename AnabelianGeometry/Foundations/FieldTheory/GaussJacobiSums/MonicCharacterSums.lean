import AnabelianGeometry.Foundations.FieldTheory.GaussJacobiSums.MonicPolynomials

noncomputable section

namespace PadicSections
namespace G
namespace HasseDavenportLift

open Polynomial Finset

variable {F R : Type} [Field F] [Fintype F] [CommRing R]

def A (χ : MulChar F R) (ψ : AddChar F R) (n : ℕ) : R := ∑ a : Fin n → F, lam χ ψ (mk n a)

theorem A_zero (χ : MulChar F R) (ψ : AddChar F R) : A χ ψ 0 = 1 := by
  simp [A, mk, lam_one]

end HasseDavenportLift
end G
end PadicSections
