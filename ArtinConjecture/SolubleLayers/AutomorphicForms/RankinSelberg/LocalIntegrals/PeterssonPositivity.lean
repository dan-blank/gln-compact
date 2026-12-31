import ArtinConjecture.GaloisFields.Statements.MassFormula.IntegrabilityFiniteVolume
import ArtinConjecture.GaloisFields.AutomorphicForms.PeterssonProduct.Positivity
import ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.FiniteCovolume
import ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.PeterssonProduct
open NumberField MeasureTheory Set
set_option synthInstance.maxHeartbeats 100000
namespace ArtinSoluble.X.A12
open Norm

theorem PhiIntJ_holds : ArtinGalois.AutomorphicHeckeAnalysis.PiB.PhiIntJ := by
  rintro h ⟨-, -, -, -, -, -, -, -, -, -, -, a, b, c, -, -, -, d, -⟩
  exact h a b c d

end ArtinSoluble.X.A12
