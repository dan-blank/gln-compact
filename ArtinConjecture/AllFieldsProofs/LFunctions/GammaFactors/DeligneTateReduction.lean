import ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.AdelicComparison
import ArtinConjecture.SolubleLayers.ZetaCocycles.FormHecke
import ArtinConjecture.SolubleLayers.ZetaCocycles.PadicHeckeCharacter
import ArtinConjecture.AllFieldsProofs.LFunctions.TateZetaComparison.FourierTransformStatement
import ArtinConjecture.AllFieldsProofs.LFunctions.TateZetaComparison.GL1ZetaIntegralStatement
import ArtinConjecture.AllFieldsProofs.LFunctions.TateZetaComparison.StandardCharacterStatement
import ArtinConjecture.AllFieldsProofs.LFunctions.GammaFactors.DeligneTateStatement
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Polynomial Filter
open scoped Classical
namespace ArtinAllFieldsProofs.Z.G
open ArtinSoluble ArtinSoluble.Z
variable {p : ℕ} [Fact p.Prime]

def HGammaTate : Prop := TateHat → TateZeta → PsiStd → ArtinAllFieldsProofs.Z.X.HeadTateFE → GammaTate

end ArtinAllFieldsProofs.Z.G
