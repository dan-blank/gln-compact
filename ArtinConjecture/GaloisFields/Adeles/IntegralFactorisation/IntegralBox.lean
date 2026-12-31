import ArtinConjecture.GaloisFields.Statements.Adeles.AntiInvariantHaarMeasure
import ArtinConjecture.GaloisFields.Families.DatumTransport.LocalNormContinuity
import ArtinConjecture.GaloisFields.Adeles.Conjugation.Main
import ArtinConjecture.GaloisFields.Adeles.Fubini.FiniteComponents
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open NumberField.InfinitePlace.Completion
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GlobalIntegralFactorisation
open ArtinGalois.AutomorphicHeckeAnalysis.AntiInvariantHaarMeasure
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.Sx ArtinGalois.AutomorphicHeckeAnalysis
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

variable {k : Fld} [NumberField k] [IsCMField k]

instance localField_borelSpace (x : LocalCorrespondence.LF) : BorelSpace x.K := ⟨rfl⟩
theorem fsc : SecondCountableTopology (FiniteAdeleRing (𝓞 k) k) := inferInstance
instance secondCountable_factor_space (g : GlobalChoices k) : SecondCountableTopology (AntiInvariantFiniteAdeles g) := @TopologicalSpace.Subtype.secondCountableTopology _ _ _ fsc

variable {g : GlobalChoices k} (ι : Type) [Fintype ι] (T : Finset (places k).V)

instance product_space_borelSpace : BorelSpace (LocalCoordinateSpace₂ g ι T) := Prod.borelSpace

end ArtinGaloisProofs.GlobalIntegralFactorisation
