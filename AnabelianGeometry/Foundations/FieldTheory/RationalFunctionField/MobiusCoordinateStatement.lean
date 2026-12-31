import Mathlib
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G

def AlgebraicClosureTransport : Prop :=
  ∀ (E E' : Type) [Field E] [Field E'] (M : IntermediateField E (HE.Cl E)) (e : E' ≃+* M),
    ∃ φ : HE.Cl E' ≃+* HE.Cl E, (∀ x : E', φ (algebraMap E' (HE.Cl E') x) = (e x : HE.Cl E)) ∧
      ∃ Φ : HE.GK E' ≃* M.fixingSubgroup, Continuous Φ ∧ Continuous Φ.symm ∧
        ∀ (σ : HE.GK E') (x : HE.Cl E'), φ (σ x) = (Φ σ : HE.GK E) (φ x)

end G
end PadicSections
