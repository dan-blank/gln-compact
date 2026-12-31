import ArtinConjecture.GaloisFields.Statements.CohomologyComparison.OccurrenceAndCuspidalPoints
import ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.RegularAlgebraicWeight
import ArtinConjecture.GaloisFields.Families.Statements.LevelSets
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.Fam
def GenTw : Prop := ∀ (x : LocalCorrespondence.LF) (n : ℕ) (σ σ' : LocalCorrespondence.Irr x n), IsThTw σ σ' → σ.Generic → σ'.Generic
def CountOpsN3 : Prop := ArtinGalois.CuspidalCohomologyInputs.CoefficientModuleIsAlgebraic → ArtinGalois.CuspidalCohomologyInputs.RegularAlgebraicModelOfHasWeight → ArtinGalois.Fam.F8B_lev.LocalComponentIsotypic → GenTw → CountOpsN2
end ArtinGalois.Fam
