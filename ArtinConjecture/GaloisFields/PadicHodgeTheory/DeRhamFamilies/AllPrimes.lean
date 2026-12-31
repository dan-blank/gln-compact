import ArtinConjecture.GaloisFields.PadicHodgeTheory.DeRhamFamilies.ImplicationsFamilyFibres
import ArtinConjecture.GaloisFields.PadicHodgeTheory.DeRhamFamilies.TrivialSubspace
import ArtinConjecture.GaloisFields.PadicHodgeTheory.DualNumberPoints.Tangent
set_option autoImplicit false
namespace ArtinGalois.PadicHodgeTateDualityStatements
def TateWeightUniqueAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.TateSenFontaineInputs.TateWeightUnique q _
def TateSenSemilinearTwistAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.TateSenFontaineInputs.TateSenSemilinearTwist q _
def FundamentalExactSeqAlgebraicAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.TateSenFontaineInputs.FundamentalExactSequenceAlgebraic q _
def FontaineRegularityCharactersAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.TateSenFontaineInputs.FontaineRegularityCharacters q _
def TateEulerCharacteristicDualityAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.TateSenFontaineInputs.TateEulerCharacteristicDuality q _
end ArtinGalois.PadicHodgeTateDualityStatements
