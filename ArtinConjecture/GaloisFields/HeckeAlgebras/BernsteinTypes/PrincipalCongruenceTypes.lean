import ArtinConjecture.GaloisFields.HeckeAlgebras.BernsteinTypes.Statements
import ArtinConjecture.GaloisFields.Statements.PrincipalSeries.Basic
import ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.LocalHeckeOperator
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql)

def HeckeLocalNonzeroOfCohomology : Prop := PadicHeckeComparisonAtPoint → ComplexHeckeComparisonAtPoint → TwistedLocalIntegrality → GelfandKazhdanDuality → (∀ {B : Base} (D : Datum B), ArtinGalois.CuspidalCohomologyInputs.P2c D ∧ ArtinGalois.CuspidalCohomologyInputs.BottomDegreeDescription D) →
  ArtinGalois.ParahoricJacquetModule.OrdinaryEigenspaceLine → ArtinGalois.ParahoricJacquetModule.TwoBlockEigenspaceLine → ArtinGalois.CuspidalCohomologyInputs.GenIn → ArtinGalois.CuspidalCohomologyInputs.FlathFactorisationOpenLevel → StrongMultiplicityOneHypothesis → LocalCorrespondence.LLC → HeckeLocalNonzero
end ArtinGalois.Fam
