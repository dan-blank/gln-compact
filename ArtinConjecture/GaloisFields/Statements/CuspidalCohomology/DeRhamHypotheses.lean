import ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.FlathHypothesis
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.CuspidalCohomologyInputs
open ArtinGalois.Fam
def CuspidalCohomologyHypothesesFlath : Prop := CuspidalCohomologyHypothesesCM ∧ FlathFactorisationOpenLevel
def CuspidalCohomologyOfFlath : Prop := CuspidalCohomologyHypothesesFlath → ∀ {B : Base} (D : Datum B), P2c D ∧ BottomDegreeDescription D
end ArtinGalois.CuspidalCohomologyInputs
