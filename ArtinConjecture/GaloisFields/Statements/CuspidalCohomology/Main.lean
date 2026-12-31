import ArtinConjecture.GaloisFields.Statements.CohomologyModel.TensorDescription
import ArtinConjecture.GaloisFields.Statements.CochainModel.InvariantSpace
import ArtinConjecture.GaloisFields.Statements.CochainModel.GaloisHeckeAction
import ArtinConjecture.GaloisFields.Statements.LocalLemmas.PrincipalSeriesPairs
import ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.Basic
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.ConsequencesOfLocalLanglands
open ArtinGalois.Fam
def GaloisSignOfLocalLanglands : Prop := (∃ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r) → StrongMultiplicityOneHypothesis → ∀ {B : Base} (D : Datum B), ArtinGalois.CuspidalCohomologyInputs.GaloisSignOnCohomology D
def OrdinaryLineOfLocalLanglands : Prop := (∃ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r) → StrongMultiplicityOneHypothesis → ArtinGalois.ParahoricJacquetModule.OrdinaryEigenspaceLine
def TwoBlockLineOfLocalLanglands : Prop := (∃ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r) → StrongMultiplicityOneHypothesis → ArtinGalois.ParahoricJacquetModule.TwoBlockEigenspaceLine
end ArtinGalois.ConsequencesOfLocalLanglands
