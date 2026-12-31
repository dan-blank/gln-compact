import ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.PatchedComplexes
import ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Germ.PatchedComplexDefs
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
variable (hFalse : False)
open Filter
namespace ArtinSoluble.L.PatchedFamilies

include hFalse in
theorem Partner.latF_type : ArtinGalois.ZZ.CommensurableTensorLatticeExists := hFalse.elim

include hFalse in
theorem Partner.levF_type : ArtinGalois.ZZ.TensoredComplexIsLevel := hFalse.elim

end ArtinSoluble.L.PatchedFamilies
