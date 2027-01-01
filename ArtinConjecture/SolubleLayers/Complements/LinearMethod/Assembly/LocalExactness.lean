import ArtinConjecture.SolubleLayers.LinearMethod.Assembly.LocalPreliminaries
import ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.LocalTypes
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.Fam.Partner
open ArtinGalois.ZZ

open LocalPreliminaries
theorem locWell_proof : type_of% (@_root_.ArtinSoluble.L.Fam.Partner.locWell_type _) := X.D10.LocWellM_holds extra lent linkF link
theorem _root_.ArtinSoluble.L.Fam.Partner.locWell : type_of% (@_root_.ArtinSoluble.L.Fam.Partner.locWell_type _) := @_root_.ArtinSoluble.L.Fam.Partner.locWell_proof

end ArtinSoluble.L.Fam.Partner
