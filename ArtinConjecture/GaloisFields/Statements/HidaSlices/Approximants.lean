import ArtinConjecture.GaloisFields.Statements.HidaSlices.ApproximantHypotheses
import ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Main
set_option autoImplicit false
open ArtinGalois.Fam (CanP Up AutomorphicInputs)
namespace ArtinGalois.ZApU
def ApprExU : Prop := ∀ [CanP], Up → AutomorphicInputs → ArtinGalois.ZV.ApprExC
end ArtinGalois.ZApU
