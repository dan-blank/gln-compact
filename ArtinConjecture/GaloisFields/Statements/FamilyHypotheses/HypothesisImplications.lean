import ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.ComplexHypotheses
import ArtinConjecture.GaloisFields.Statements.CohomologyComparison.CountOperators
set_option autoImplicit false
namespace ArtinGalois.Fam
def LiftIn : Prop := OpsIn2 ∧ GalStabIn ∧ IwasawaCompleteForOpenIdeals ∧ OpenFin
def GaloisHeckeOfLift : Prop := LiftIn → ComplexGaloisHeckeProperty
def H0_hmul_N : Prop := LiftIn → H0_hmul
def GaloisSubgroupOfLift : Prop := LiftIn → ComplexGaloisSubgroupProperty
def LevelZeroPropertyOfLift : Prop := LiftIn → LevelZeroDirectSummand → ComplexLevelZeroProperty
def LevelZeroIsobaricOfLift : Prop := LiftIn → SpecializedCohomologyLowDegrees → LevelZeroDirectSummand → (∀ (B : Base) (D : Datum B), ArtinGalois.CuspidalCohomologyInputs.EigensystemIsIsobaric D) → ComplexLevelZeroIsobaricProperty
end ArtinGalois.Fam
