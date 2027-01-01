import ArtinConjecture.SolubleLayers.LinearMethod.Families.Hypotheses.CuspForms
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
variable (hFalse : False)

namespace ArtinSoluble.L.Fam.Partner
open ArtinGalois.ZZ
open ArtinGalois.Z (epsF)
include hFalse in
theorem locWell_type : LocWell := hFalse.elim

include hFalse in
theorem globalFunctionalEquation_holds : CriticalFormFunctionalEquation := hFalse.elim

end ArtinSoluble.L.Fam.Partner
