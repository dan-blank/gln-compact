import ArtinConjecture.GaloisFields.Statements.LocalParameters.GenericityExponents
set_option autoImplicit false
open NumberField MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.ParameterGenericNonempty
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicHeckeAnalysis.L8

def FixDataNonempty : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (r : ℕ), 0 < r → Nonempty (ArtinGalois.AdelicMeasuresSpectralDensities.Fix k r)

end ArtinGalois.AutomorphicHeckeAnalysis.ParameterGenericNonempty
