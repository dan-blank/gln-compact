import ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.UniformiserDensityStatement
import ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.FrobeniusValueStatement
import ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.PadicAvatarStatement
import ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.AlgebraicityStatement
import ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.WeightUniquenessStatement
import ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.ModulusAbovePStatement
import ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.RankOneTwistAvatarStatement
import ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.CriticalityStatement
import ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.PeriodComparison
import ArtinConjecture.AllFieldsProofs.LFunctions.PeriodComparison.PeriodFactorStatement
import ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.GaloisCharacterStatement
import ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.SmoothPartOpenKernelStatement
import ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.SmoothPartStatement
import ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.AvatarReciprocityStatement
import ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.LocalComponentStatement
import ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.NormCharacterAdelic
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.Z.G

def DenseRecAll : Prop := ∀ (p : ℕ) [Fact p.Prime], DenseRec (p := p)

def FrobValAll : Prop := ∀ (p : ℕ) [Fact p.Prime], FrobVal (p := p)

def HeckePadicAll : Prop := ∀ (p : ℕ) [Fact p.Prime], HeckePadic (p := p)

def AlgOfEqAll : Prop := ∀ (p : ℕ) [Fact p.Prime], AlgOfEq (p := p)

def WtUniqueAll : Prop := ∀ (p : ℕ) [Fact p.Prime], WtUnique (p := p)

def LevelAboveAll : Prop := ∀ (p : ℕ) [Fact p.Prime], LevelAbove (p := p)

def CriticalTwistAvatarAllPrimes : Prop := ∀ (p : ℕ) [Fact p.Prime], CriticalTwistAvatar (p := p)

def CritIffAll : Prop := ∀ (p : ℕ) [Fact p.Prime], CritIff (p := p)

def OmegaEqAll : Prop := ∀ (p : ℕ) [Fact p.Prime], OmegaEq (p := p)

def PerEqAll : Prop := ∀ (p : ℕ) [Fact p.Prime], PerEq (p := p)

def CharOfRecAll : Prop := ∀ (p : ℕ) [Fact p.Prime], CharOfRec (p := p)

def SmoothPartOpenKernelAllPrimes : Prop := ∀ (p : ℕ) [Fact p.Prime], SmoothPartOpenKernel (p := p)

def HeckeOfSmoothPartAllPrimes : Prop := ∀ (p : ℕ) [Fact p.Prime], HeckeOfSmoothPart (p := p)

def AvatarOfReciprocityAllPrimes : Prop := ∀ (p : ℕ) [Fact p.Prime], AvatarOfReciprocity (p := p)

def SmoothPartLocalEqAllPrimes : Prop := ∀ (p : ℕ) [Fact p.Prime], SmoothPartLocalEq (p := p)

end ArtinAllFieldsProofs.Z.G
