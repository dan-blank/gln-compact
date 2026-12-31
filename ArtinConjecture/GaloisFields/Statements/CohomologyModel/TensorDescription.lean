import ArtinConjecture.GaloisFields.Statements.CohomologyModel.BottomDegree
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGalois.HarmonicCochainModel
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
section carriers
variable {B : Base} {D : Datum B} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ} (M : CohomologyModelData D Uw S A)
def toEnd (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] : (E ≃ₗᵢ[ℂ] E) →* Module.End ℂ E where
  toFun f := f.toLinearEquiv.toLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl
end carriers
end ArtinGalois.HarmonicCochainModel
