import ArtinConjecture.GaloisFields.Statements.RelativeTraceFormula.WeylIntegration
import ArtinConjecture.GaloisFields.Statements.Hypotheses.DeligneLocalConstants
import ArtinConjecture.GaloisFields.Assembly.PrimeRankTowers.SatakeShape
import Functoriality.Statements.Statements.LocalLanglands.Conductors
set_option autoImplicit false
namespace ArtinGalois.BaseChangeLemmaOfInputs
open ArtinGalois.AsaiFamilyMasses ArtinGalois.PW
def FamilySystemOfTrivialForm : Prop := ArtinGalois.LocalGlobalCompatibilityInputs.One → FamilySystemReduction
def FunEqOfConductors : Prop := ArtinGalois.DeligneLocalConstants.Loc → WeilDeligneDictionary.Conductors → MemShape → TwistedFunctionalEquationReduction
def FWt : Prop := ArtinGalois.DeligneLocalConstants.Loc → WeilDeligneDictionary.Conductors → MemShape → FamilyFunctionalEquation₃ → UniformEpsilonGammaBound → NWt
def GlobalEpsilonOfLocalConstants : Prop := ArtinGalois.DeligneLocalConstants.Loc → WeilDeligneDictionary.Conductors → GlobalEpsilonOfConductorFormula
def FSpecN : Prop := MemShape → NSpecN
def FFamCount : Prop := WeilDeligneDictionary.Conductors → ArtinGalois.LocalGlobalCompatibilityInputs.One → ArtinGalois.LocalGlobalCompatibilityInputs.HeckeCharacterRankOneForm → ArtinGalois.LocalGlobalCompatibilityInputs.CompOne → NFamCount
end ArtinGalois.BaseChangeLemmaOfInputs
