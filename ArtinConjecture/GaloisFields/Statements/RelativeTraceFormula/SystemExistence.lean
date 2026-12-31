import ArtinConjecture.GaloisFields.Statements.RelativeTraceFormula.FunctionalEquationWeights
import ArtinConjecture.GaloisFields.Statements.BaseChange.IntermediateStatements
set_option autoImplicit false
namespace ArtinGalois.BaseChangeLemmaOfInputs
def FamilySystemOfNearParameter : Prop := ArtinGalois.BaseChangeIntermediate.NearPar → FamilySystemOfTrivialForm
def FamilyConvexityOfNearParameter : Prop := ArtinGalois.BaseChangeIntermediate.NearPar → FamilyConvexityReduction
def FunEqOfNearParameter : Prop := ArtinGalois.BaseChangeIntermediate.NearPar → ArtinGalois.LocalGlobalCompatibilityInputs.One → FunEqOfConductors
def GAs : Prop := ArtinGalois.BaseChangeIntermediate.NearPar → NAs
def GWt : Prop := ArtinGalois.BaseChangeIntermediate.NearPar → FWt
def GFamCount : Prop := ArtinGalois.BaseChangeIntermediate.NearPar → FFamCount
def GSpecN : Prop := ArtinGalois.BaseChangeIntermediate.NearPar → FSpecN
end ArtinGalois.BaseChangeLemmaOfInputs
