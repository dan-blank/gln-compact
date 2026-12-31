import Mathlib
import AnabelianGeometry.Foundations.Valuations.ReesIzumi.Statement

noncomputable section

namespace PadicSections
namespace G
namespace RealQuadraticModularity

open Classical Finset NumberField
open scoped commutatorElement

def ac (W : Subgroup (HE.GK ℚ)) (κ : HilbertQuasimodularForms.T (Fx W) → Matrix (Fin 2) (Fin 2) (PadicAlgCl 2)) :
    MvPolynomial (HilbertQuasimodularForms.T (Fx W) × Fin 2) (PadicAlgCl 2) →ₐ[PadicAlgCl 2]
      MvPolynomial (HilbertQuasimodularForms.T (Fx W) × Fin 2) (PadicAlgCl 2) :=
  MvPolynomial.aeval fun v => ∑ j, κ v.1 v.2 j • MvPolynomial.X (v.1, j)

end RealQuadraticModularity
end G
end PadicSections
