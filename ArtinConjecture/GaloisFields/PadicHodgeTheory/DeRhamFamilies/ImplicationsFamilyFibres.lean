import ArtinConjecture.GaloisFields.PadicHodgeTheory.DeRhamFamilies.TateCohomology
import ArtinConjecture.GaloisFields.PadicHodgeTheory.TwoSidedSeries.Defs
set_option autoImplicit false
open ArtinSoluble.P PadicHodge
namespace ArtinGalois.DeRhamStatementsOfTateInputs
variable {p : ℕ} [Fact p.Prime]
open ArtinGalois.DeRhamFamilies ArtinGalois.TateSenFontaineInputs

def PositiveWeightExtensionOfTateSen : Prop := @TateEulerCharacteristicDuality p _ → @TateSenSemilinearTwist p _ → @TateWeightUnique p _ → @FundamentalExactSequenceAlgebraic p _ → @FontaineRegularityCharacters p _ → @CrystallineExtensionPositiveWeights p _
end ArtinGalois.DeRhamStatementsOfTateInputs
