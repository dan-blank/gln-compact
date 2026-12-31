import Mathlib
import AnabelianGeometry.Foundations.FunctionFields.FinitenessOfPoints.Main

universe u

noncomputable section

namespace PadicSections
namespace H

abbrev TOm : Type := AlgebraicClosure ℚ

structure JacobianGaloisData (A : Type) [AddCommGroup A] where
  κ : TOm × TOm → A
  act : (TOm ≃ₐ[ℚ] TOm) →* AddMonoid.End A

variable {A : Type} [AddCommGroup A]

def HomothetyRigidity (D : JacobianGaloisData A) : Prop := ∀ d : ℤ, 1 < d →
  {c | c ∈ testPts TOm ∧ ∃ c' ∈ testPts TOm, D.κ c' = d • D.κ c}.Finite

end H
end PadicSections

end
