import Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
import ArtinConjecture.GaloisFields.Statements.ZetaCocycle.ValueAtZero
import ArtinConjecture.GaloisFields.Statements.LocalZetaIntegrals.GrowthAndConvergence
import ArtinConjecture.GaloisFields.PadicGroups.JacquetModules.BlockWeight
import ArtinConjecture.GaloisFields.LFunctions.GodementJacquetLocal.LaurentPolynomialValue
import Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.ZelevinskyTheorems
set_option autoImplicit false
open MeasureTheory Matrix Complex LocalCorrespondence ArtinGalois.AutZ SymplecticTransfer AdelicSymplecticBasics
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalZetaFourier
variable {x : LocalCorrespondence.LF} {n : ℕ}
instance borelSpace_generalLinear : BorelSpace (x.G n) := ⟨rfl⟩

end ArtinGaloisProofs.LocalZetaFourier
