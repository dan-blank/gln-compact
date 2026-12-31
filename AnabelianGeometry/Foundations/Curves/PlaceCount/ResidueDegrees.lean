import Mathlib
import AnabelianGeometry.Foundations.Curves.PlaceCount.FrobeniusFixedPlaces
import AnabelianGeometry.Foundations.ClassFieldTheory.TameDescent.TransportStatements

noncomputable section

namespace PadicSections
namespace G
namespace PlaceDegreeResidueField

open B HR GeometricTowerFields

variable {p : ℕ} {K : Type} [Field K]

section Phi

variable (hp : p.Prime) (ka : Type) [Field ka] [Finite ka] [CharP ka p]

def phi (x : HPlace (kk p K) (LL p K)) : ValuationSubring (ConstantFieldCompositum₃ ka K) :=
  x.1.comap (IntermediateField.equivOfEq (GeometricTowerConstants.constantExtension_eq p ka K hp)).symm.toAlgHom.toRingHom

theorem phi_inj : Function.Injective (phi (K := K) hp ka) := by
  intro x y h
  apply Subtype.ext
  ext a
  have h1 : IntermediateField.equivOfEq (GeometricTowerConstants.constantExtension_eq p ka K hp) a ∈ phi hp ka x ↔
      IntermediateField.equivOfEq (GeometricTowerConstants.constantExtension_eq p ka K hp) a ∈ phi hp ka y := by rw [h]
  simpa [phi, ValuationSubring.mem_comap] using h1

end Phi

end PlaceDegreeResidueField
end G
end PadicSections
