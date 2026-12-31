import ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.AlgebraicityStatement
import ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.AvatarReciprocityStatement
import ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.GaloisCharacterStatement
import ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.CriticalityStatement
import ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.UniformiserDensityStatement
import ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.ComplexEmbeddingsStatement
import ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.FrobeniusValueStatement
import ArtinConjecture.AllFieldsProofs.LFunctions.GammaFactors.CongruenceStatement
import ArtinConjecture.AllFieldsProofs.LFunctions.GammaFactors.ShiftStatement
import ArtinConjecture.AllFieldsProofs.LFunctions.GammaFactors.DeligneTateStatement
import ArtinConjecture.AllFieldsProofs.LFunctions.GammaFactors.HeckeCharacterStatement
import ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.SmoothPartStatement
import ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.PadicAvatarStatement
import ArtinConjecture.AllFieldsProofs.LFunctions.GammaFactors.DeligneTateReduction
import ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.NormCharacterAdelic
import ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.ModulusAbovePStatement
import ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.PeriodComparison
import ArtinConjecture.AllFieldsProofs.LFunctions.PeriodComparison.PeriodFactorStatement
import ArtinConjecture.AllFieldsProofs.LFunctions.TateZetaComparison.StandardCharacterStatement
import ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.RankOneTwistAvatarStatement
import ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.LocalComponentStatement
import ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.SmoothPartOpenKernelStatement
import ArtinConjecture.AllFieldsProofs.LFunctions.TateZetaComparison.FourierTransformStatement
import ArtinConjecture.AllFieldsProofs.LFunctions.TateZetaComparison.GL1ZetaIntegralStatement
import ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.TrivialWeightZeroStatement
import ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.WeightUniquenessStatement
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.Z.G
variable {p : ℕ} [Fact p.Prime]

def CriticalWeightsReduction : Prop := CriticalTwistAvatar (p := p) → LevelAbove (p := p) → HeckePadic (p := p) → FrobVal (p := p) →
  DenseRec (p := p) → AlgOfEq (p := p) → CritIff (p := p) → PerEq (p := p) → OmegaEq (p := p) → ExtensionOfBaseTotallyComplex (p := p) →
  ModulusIsLevel (p := p) → CriticalWeightsAgree (p := p)

def CriticalTwistReduction : Prop := CharOfRec (p := p) → SmoothPartOpenKernel (p := p) → HeckeOfSmoothPart (p := p) → AvatarOfReciprocity (p := p) → TrivW0 →
  EmbSurj → CritIff (p := p) → ExtensionOfBaseTotallyComplex (p := p) → ModulusIsLevel (p := p) → CriticalCharFromTwist (p := p)

def GammaFactorsReduction : Prop := CriticalWeightsAgree (p := p) → WtUnique (p := p) → SmoothPartLocalEq (p := p) → GammaCongr →
  HeckeGammaLocalLanglands → GammaTate → GammaShift → GammaFactorsAgree (p := p)

def CriticalWeightsReductionAllPrimes : Prop := ∀ (p : ℕ) [Fact p.Prime], CriticalWeightsReduction (p := p)
def CriticalTwistReductionAllPrimes : Prop := ∀ (p : ℕ) [Fact p.Prime], CriticalTwistReduction (p := p)
def GammaFactorsReductionAllPrimes : Prop := ∀ (p : ℕ) [Fact p.Prime], GammaFactorsReduction (p := p)

end ArtinAllFieldsProofs.Z.G
