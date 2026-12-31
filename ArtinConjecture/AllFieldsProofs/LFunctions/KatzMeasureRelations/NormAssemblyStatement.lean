import ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRelations.GaloisProjectionStatement
import ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRelations.LevelInsertStatement
import ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRelations.ModulusInsertStatement
import ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRelations.FrobeniusTranslationStatement
import ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRelations.PullbackContinuityStatement
import ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRelations.ProjectionExistenceStatement
import ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRelations.KatzIntegralReadingStatement
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Polynomial Filter
open scoped Classical
namespace ArtinAllFieldsProofs.Z.G
open ArtinSoluble ArtinSoluble.Z

variable {p : ℕ} [Fact p.Prime]

def NormRelationReduction : Prop := HeadProjGal (p := p) → HeadLevelInsert → HeadModulusInsert (p := p) → HeadFrobUnif (p := p) →
  HeadPullCont (p := p) → HeadProjExists → HeadKatzRead (p := p) → KatzMeasureNormRelation (p := p)

end ArtinAllFieldsProofs.Z.G
