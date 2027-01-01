import ArtinConjecture.GaloisFields.Statements.CohomologyModel.Basic
import ArtinConjecture.GaloisFields.Statements.TotallyComplexFields.GeneralLinearGeometry
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGalois.HarmonicCochainModel
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
def groupAlgebraAdjoint {G : Type} [Group G] (T : MonoidAlgebra ℂ G) : MonoidAlgebra ℂ G :=
  T.coeff.sum fun g a => MonoidAlgebra.single g⁻¹ (starRingEnd ℂ a)
end ArtinGalois.HarmonicCochainModel
