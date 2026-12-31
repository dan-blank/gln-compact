import ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.Circle
import ArtinConjecture.GaloisFields.PadicHodgeTheory.DeRhamFamilies.TrivialSubspace
import ArtinConjecture.SolubleLayers.PadicPeriods.Statement
set_option autoImplicit false
namespace ArtinGalois.PadicHodgeTateDualityStatements
def Open178C : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.FrobeniusAnnulusCircle.Open178 q _
end ArtinGalois.PadicHodgeTateDualityStatements
