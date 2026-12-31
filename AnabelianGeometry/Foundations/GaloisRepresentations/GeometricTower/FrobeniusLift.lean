import Mathlib
import AnabelianGeometry.Foundations.GaloisRepresentations.GeometricTower.GeometricSubgroup
import AnabelianGeometry.Foundations.LFunctions.GeometricTower.FrobeniusExistence

noncomputable section

namespace PadicSections
namespace G

open GeometricTowerFields

theorem existsFrobeniusLift_holds : ExistsFrobeniusLift := by
  intro p hp ka K _ _ _ _ _ hK
  obtain ⟨σ, hσ⟩ := FrobeniusTowerRestriction.exists_frobenius_holds p ka K hp hK
  exact ⟨σ, fun c => hσ c c.2⟩

end G
end PadicSections
